#include <mod/amlmod.h>
#include <mod/logger.h>
#include <cmath>
#include <cstdint>
#include <ctime>

MYMOD(net.fpdrive.mod, FPDrive, 0.2, User)

struct V { float x, y, z; };
static V operator+(V a, V b){ return {a.x+b.x, a.y+b.y, a.z+b.z}; }
static V operator-(V a, V b){ return {a.x-b.x, a.y-b.y, a.z-b.z}; }
static V operator*(V a, float s){ return {a.x*s, a.y*s, a.z*s}; }
static float Dot(V a, V b){ return a.x*b.x + a.y*b.y + a.z*b.z; }
static V Cross(V a, V b){ return {a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x}; }
static float Len(V a){ return sqrtf(Dot(a,a)); }
static V Norm(V a){ float l = Len(a); return l > 0.0001f ? a*(1.0f/l) : V{0,0,0}; }

struct Mat { V right; uint32_t flags; V fwd; uint32_t p1; V up; uint32_t p2; V pos; uint32_t p3; };

static void* (*FindPlayerPed)(int);
static void* (*GetHier)(void*);
static int   (*BoneIndex)(void*, int);
static Mat*  (*BoneArray)(void*);
static void  (*CopyToRwCam)(void*, bool);
static void  (*SetNearClip)(void*, float);
static void* pCamera;
static void** pScene;

static V     g_headLocal;
static bool  g_haveHead = false;
static void* g_lastVeh = nullptr;
static int   g_gear = 1, g_dir = 0;
static float g_shiftStart = -10.0f;

static float Now(){
    timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    static time_t base = t.tv_sec;
    return (t.tv_sec - base) + t.tv_nsec * 1e-9f;
}
static Mat* EntMat(void* e){ return *(Mat**)((char*)e + 0x14); }

static bool IsCarOrTruck(int m){
    static const short no[] = {
        448,461,462,463,468,471,521,522,523,581,586,481,509,510,      // motor, sepeda, quad
        430,446,452,453,454,472,473,484,493,595,                      // kapal
        417,425,447,460,469,476,487,488,497,511,512,513,519,520,548,553,563,577,592,593, // udara
        449,537,538,569,570,590,441,464,465,501,564,594 };            // kereta, RC
    for(short n : no) if(n == m) return false;
    return m >= 400 && m <= 611;
}

// Kendaraan pemain lokal jika mobil/truk, selain itu nullptr
static void* PlayerCar(void* ped){
    if(!ped || !(*(uint8_t*)((char*)ped + 0x485) & 1)) return nullptr;
    void* veh = *(void**)((char*)ped + 0x590);
    if(!veh || !EntMat(veh)) return nullptr;
    return IsCarOrTruck(*(int16_t*)((char*)veh + 0x26)) ? veh : nullptr;
}

// Gigi dihitung dari kecepatan (km/jam), dengan jeda 5 km/jam agar tidak bolak-balik
static void UpdateGear(void* veh){
    static V lastPos; static float lastT = 0, kmh = 0;
    static const float up[] = { 0, 20, 40, 65, 95 };
    float now = Now();
    V p = EntMat(veh)->pos;
    if(veh != g_lastVeh){
        g_lastVeh = veh; g_gear = 1; g_haveHead = false;
        lastPos = p; lastT = now; kmh = 0;
        g_dir = 1; g_shiftStart = now + 2.0f;   // gerakan tes 2 detik setelah naik
    }
    if(now - lastT >= 0.2f){
        float v = Len(p - lastPos) / (now - lastT) * 3.6f;
        if(v < 400) kmh = v;
        lastPos = p; lastT = now;
    }
    if(now - g_shiftStart < 0.9f) return;
    if(g_gear < 5 && kmh > up[g_gear]){ g_gear++; g_dir = 1; g_shiftStart = now; }
    else if(g_gear > 1 && kmh < up[g_gear-1] - 5){ g_gear--; g_dir = -1; g_shiftStart = now; }
}

static V Rot(V v, V axis, float c, float s){
    return v*c + Cross(axis, v)*s + axis*(Dot(axis, v)*(1-c));
}

// Putar tulang ids[] di sekitar pivot agar arah 'from' menjadi arah 'to'
static void Swing(Mat* m, void* h, const int* ids, int n, V pivot, V from, V to){
    from = Norm(from); to = Norm(to);
    V ax = Cross(from, to);
    float s = Len(ax), c = Dot(from, to);
    if(s < 0.001f) return;
    ax = ax * (1.0f/s);
    for(int i = 0; i < n; i++){
        int k = BoneIndex(h, ids[i]);
        if(k < 0) continue;
        m[k].right = Rot(m[k].right, ax, c, s);
        m[k].fwd   = Rot(m[k].fwd, ax, c, s);
        m[k].up    = Rot(m[k].up, ax, c, s);
        m[k].pos   = pivot + Rot(m[k].pos - pivot, ax, c, s);
    }
}

static void MoveHand(Mat* m, void* h, Mat* car){
    float t = Now() - g_shiftStart;
    if(t < 0 || t > 0.9f) return;
    int iS = BoneIndex(h, 22), iE = BoneIndex(h, 23), iW = BoneIndex(h, 24);
    if(iS < 0 || iE < 0 || iW < 0) return;

    float w = t < 0.25f ? t/0.25f : (t > 0.65f ? (0.9f - t)/0.25f : 1.0f);
    w = w*w*(3 - 2*w);
    float push = 0;
    if(t > 0.25f) push = fminf((t - 0.25f)/0.25f, 1.0f) * 0.10f * g_dir;

    V S = m[iS].pos, E = m[iE].pos, W = m[iW].pos;
    V knob = S + car->right*0.18f + car->fwd*(0.32f + push) - car->up*0.38f;
    V T = W + (knob - W)*w;

    // IK dua tulang: bahu - siku - pergelangan
    float a = Len(E - S), b = Len(W - E);
    V dir = Norm(T - S);
    float d = fminf(fmaxf(Len(T - S), fabsf(a-b) + 0.01f), a + b - 0.01f);
    float x = (a*a - b*b + d*d) / (2*d);
    float y = sqrtf(fmaxf(a*a - x*x, 0.0f));
    V pole = car->right*0.6f - car->up;            // siku ke luar bawah
    V side = Norm(pole - dir*Dot(pole, dir));
    V newE = S + dir*x + side*y;

    static const int arm[]  = { 22, 23, 24, 25, 26 };
    static const int fore[] = { 23, 24, 25, 26 };
    Swing(m, h, arm, 5, S, E - S, newE - S);
    V E2 = m[iE].pos;
    Swing(m, h, fore, 4, E2, m[iW].pos - E2, S + dir*d - E2);
}

DECL_HOOKv(PedRender, void* ped)
{
    if(ped == FindPlayerPed(-1)){
        void* veh = PlayerCar(ped);
        void* clump = *(void**)((char*)ped + 0x18);
        void* h = (veh && clump) ? GetHier(clump) : nullptr;
        if(h){
            Mat* m = BoneArray(h);
            Mat* car = EntMat(veh);
            int head = BoneIndex(h, 6);
            if(head >= 0){
                V rel = m[head].pos - car->pos;
                g_headLocal = { Dot(rel, car->right), Dot(rel, car->fwd), Dot(rel, car->up) };
                g_haveHead = true;
            }
            MoveHand(m, h, car);
            static const int hide[] = { 6, 7, 8 };         // sembunyikan kepala
            for(int id : hide){
                int k = BoneIndex(h, id);
                if(k < 0) continue;
                m[k].right = m[k].right*0.001f;
                m[k].fwd = m[k].fwd*0.001f;
                m[k].up = m[k].up*0.001f;
            }
        }
    }
    PedRender(ped);
}

DECL_HOOKv(CameraProcess, void* self)
{
    CameraProcess(self);
    void* veh = PlayerCar(FindPlayerPed(-1));
    if(!veh){ g_lastVeh = nullptr; g_haveHead = false; return; }
    UpdateGear(veh);
    Mat* cam = EntMat(pCamera);
    if(!g_haveHead || !cam) return;
    Mat* car = EntMat(veh);
    V pos = car->pos + car->right*g_headLocal.x
          + car->fwd*(g_headLocal.y - 0.12f) + car->up*(g_headLocal.z + 0.08f);
    // cam->fwd masih arah kamera game (ikut geseran layar)
    V f = Norm(cam->fwd);
    float yaw = atan2f(Dot(f, car->right), Dot(f, car->fwd));
    float pitch = asinf(fmaxf(-1.0f, fminf(1.0f, Dot(f, car->up)))) + 0.15f;
    pitch = fmaxf(-0.6f, fminf(0.5f, pitch));
    V dir  = car->fwd*cosf(yaw) + car->right*sinf(yaw);
    V side = car->right*cosf(yaw) - car->fwd*sinf(yaw);
    cam->right = side * -1.0f;   // sumbu "right" kamera GTA menghadap kiri
    cam->fwd = dir*cosf(pitch) + car->up*sinf(pitch);
    cam->up  = car->up*cosf(pitch) - dir*sinf(pitch);
    cam->pos = pos;
    if(pScene && pScene[1]) SetNearClip(pScene[1], 0.05f);
    CopyToRwCam(pCamera, true);
}

ON_MOD_LOAD()
{
    logger->SetTag("FPDrive");
    void* gta = aml->GetLibHandle("libGTASA.so");
    if(!gta){ logger->Error("libGTASA.so tidak ditemukan"); return; }
    #define GET(var, name) \
        *(uintptr_t*)&var = aml->GetSym(gta, name); \
        if(!var){ logger->Error("Simbol hilang: %s", name); return; }
    GET(FindPlayerPed, "_Z13FindPlayerPedi");
    GET(GetHier,       "_Z31GetAnimHierarchyFromSkinClumpP7RpClump");
    GET(BoneIndex,     "_Z16RpHAnimIDGetIndexP16RpHAnimHierarchyi");
    GET(BoneArray,     "_Z30RpHAnimHierarchyGetMatrixArrayP16RpHAnimHierarchy");
    GET(CopyToRwCam,   "_ZN7CCamera23CopyCameraMatrixToRWCamEb");
    GET(SetNearClip,   "_Z24RwCameraSetNearClipPlaneP8RwCameraf");
    GET(pCamera,       "TheCamera");
    GET(pScene,        "Scene");
    HOOKSYM(PedRender,     gta, "_ZN4CPed6RenderEv");
    HOOKSYM(CameraProcess, gta, "_ZN7CCamera7ProcessEv");
    logger->Info("FPDrive aktif");
}
