// C11. Candidate generator only. Every obligation is checked again in Lean.
// Run via reproduce.py, which creates a fresh output directory.
#include "model.h"

enum { SIZE = 1 << 20, MAX = 1300000, TOP = 751 };
enum { COARSE, PRICE, REFINE, SELECT, WRITE };
#define WALLS (bit(NW) - 1)

// Items, visible walls, and visible monsters have separate compact indices.
// L is the lower bound on ordinary damage, n and b are spent tools,
// h and q bound hatred and collected shields from below.
typedef struct {
    Bits x, w;
    unsigned m;
    short L;
    unsigned char n, b, h, q;
} State;
typedef struct { State *v; int sz, cap; } Queue;

static State a[MAX];
static Queue todo[TOP];
static int head[SIZE], next[MAX], ranked[MAX], first[160], used, live;
static int fixed, mode, now, ask, total, detailed;
static int serial[MAX], byId[MAX], tally[10], visits[5];
static long long queries, edges, links, selves, tops;
static Bits target;
static int best;
static FILE *ref;

// Hash only the item set. Compare full state fields inside each bucket.
static int key(Bits x) {
    return (x * UINT64_C(0x9e3779b97f4a7c15)) >> (64-20);
}
static int covers(State u, State v) {
    return u.n <= v.n && u.b <= v.b && u.h <= v.h && u.q <= v.q && u.L <= v.L
        && !(v.w & ~u.w) && !(v.m & ~u.m);
}
static int contains(State s) {
    for (int i=head[key(s.x)]; i; i=next[i])
        if (a[i].x == s.x && covers(a[i], s)) return i;
    return 0;
}
static void add(State s) {
    int *p = head + key(s.x);
    while (*p) {
        int i = *p;
        if (a[i].x == s.x && covers(s, a[i])) {
            *p = next[i];
            live--;
        } else p = next + i;
    }
    if (++used >= MAX) abort();
    a[used] = s;
    next[used] = head[key(s.x)];
    head[key(s.x)] = used;
    live++;
}

// Six bits per printable digit, least-significant digit first.
static void send(FILE *fp, Bits part, int count) {
    for (int i=0; i<count; i++) {
        if (fputc(48 + (part & 63), fp) == EOF) abort();
        part >>= 6;
    }
    assert(!part);
}
static void emit(FILE *out, State s, int fine, unsigned offset) {
    Bits bits[3] = {0};
    int n=0, w=0, m=0;
    for (int i=0; i<169; i++) {
        int t=map[i], ok=(i==7);
        if (t==1) ok = (s.w >> w++) & 1;
        else if (t>=200 && i!=7) ok = (s.m >> m++) & 1;
        else if (t>1 && t<86) ok = (s.x >> n++) & 1;
        if (ok) bits[i/60] |= bit(i%60);
    }
    send(out, bits[0], 10);
    send(out, bits[1], 10);
    send(out, bits[2], 9);
    assert(s.L<1024 && s.n<=4 && s.b<=5 && s.h<32 && s.q<4);
    unsigned price = s.L + (s.n<<10) + (s.b<<13) + (s.h<<16) + (s.q<<21) + (fine<<23);
    send(out, price, 4);
    send(out, offset, 5);
}

static void selectRow(int i);
static int lowestPrice(State t) {
    int score=TOP;
    for (int i=head[key(t.x)]; i; i=next[i]) {
        State u = a[i];
        if (u.x==t.x && u.L<score && u.n<=t.n && u.b<=t.b && !(t.w & ~u.w) && !(t.m & ~u.m))
            score = u.L;
    }
    return score;
}

static void consider(State t, Reach g, int cost, int limit) {
    t.x |= g.items;
    t.m |= g.enemies;
    t.w |= g.walls;
    if (mode==SELECT || mode==WRITE) {
        t.L += cost;
        if (mode==WRITE) edges++;
        if (now && !(t.x & ~a[now].x) && covers(a[now], t)) {
            if (mode==WRITE) selves++;
            return;
        }
        if (t.L >= TOP) {
            if (mode==WRITE) tops++;
            return;
        }
        if (t.n>=4) t.w = WALLS;
        int z = contains(t);
        if (!z) { fprintf(stderr, "missing row at %d\n",now); exit(1); }
        if (mode==SELECT) { selectRow(z); return; }
        assert(serial[z]>0);
        send(ref, serial[z], 4);
        links++;
        return;
    }
    // Once all four picks are spent, granting visibility of extra walls is harmless.
    if (t.n>=4) t.w = WALLS;
    if (mode==PRICE) {
        if (t.x==a[now].x && t.m==a[now].m && t.w==a[now].w) return;
        if (cost>=limit) return;
        int need = lowestPrice(t);
        if (need>limit) need = limit;
        if (need-cost>ask) ask = need-cost;
        return;
    }
    queries++;
    t.L += cost;
    if (t.L>=TOP || t.L>=limit) return;
    if (mode==COARSE) t.h = t.q = 0;
    if (contains(t)) return;
    Queue *v = todo + t.L;
    if (v->sz == v->cap) {
        v->cap = v->cap ? v->cap*2 : 256;
        v->v = realloc(v->v, sizeof(State)*v->cap);
        if (!v->v) abort();
    }
    v->v[v->sz++] = t;
}

static void process(State s) {
    Bits x = s.x;
    int A=10+pop(x&kind[27]), D=10+pop(x&kind[28]), q=pop(x&kind[29]);
    int hp=income(x), nb=pop(x&kind[49]), np=pop(x&kind[47]);
    if (A>=19) {
        int z = hp - loss(245,A,D,10*q,0) - loss(229,A,D,10*q,0);
        int goal = (s.x==target && s.n==4 && s.b==5) ? 13 : 12;
        if (mode==PRICE) {
            if (z-goal>ask) ask=z-goal;
        } else if (mode>=REFINE && z-s.L>goal) {
            fprintf(stderr, "uncovered terminal at %d\n",now);
            exit(1);
        } else if (z-s.L>best) best=z-s.L;
    }
    if (A>=19 && (s.m&bit(redIndex))) consider(s, around[RED], 0, TOP);
    if (s.n<np) {
        for (Bits u=s.w; u;) {
            Reach g = around[wall[take(&u)]];
            State t = s;
            t.n++;
            consider(t,g,0,TOP);
        }
    }
    for (Bits u=s.m; u;) {
        int p = monster[take(&u)], e = map[p];
        if (e==245) continue;
        Reach g = around[p];
        State t = s;
        if (s.b<nb) {
            t.b++;
            consider(t,g,0,TOP);
            t.b--;
        }
        if (mode<=PRICE || (mode>=SELECT && now<=fixed)) {
            t.h = t.q = 0;
            int fee = loss(e,A,D,10*(e==221 ? 0 : q),0);
            if (s.L+fee<hp || mode==PRICE) consider(t,g,fee,hp);
        } else {
            t.h = (e==221 ? s.h/2 : s.h)+2;
            for (int j=s.q; j<=q; j++) {
                t.q = j;
                int fee = loss(e,A,D,10*j,s.h);
                if (s.L+fee<hp) consider(t,g,fee,hp);
            }
        }
    }
}
static void selectRow(int i) {
    if (serial[i]) return;
    serial[i] = ++total;
    byId[total] = i;
    visits[a[i].n]++;
    if (i>fixed) detailed++;
    int previous = now;
    now = i;
    process(a[i]);
    now = previous;
}
static void forward(int phase) {
    mode = phase;
    best = -2000;
    consider((State){0},around[START],0,TOP);
    for (int i=0; i<TOP; i++) {
        Queue *v = todo + i;
        for (int j=0; j<v->sz; j++) {
            State t = v->v[j];
            if (!contains(t)) { add(t); process(t); }
        }
        free(v->v);
        *v = (Queue){0};
    }
    printf("phase %d best %d live %d allocated %d cumulative queries %lld\n",
           phase,best,live,used,queries);
}

// Processing supersets first gives successor prices before they are needed.
static void threshold(void) {
    fixed = used;
    mode = PRICE;
    for (int k=0; k<SIZE; k++) {
        for (int i=head[k]; i; i=next[i]) {
            State s = a[i];
            int weight = pop(s.x)+pop(s.w)+pop(s.m);
            ranked[i] = first[weight];
            first[weight] = i;
            a[i].L = TOP;
        }
    }
    for (int d=159; d>=0; d--) {
        for (int i=first[d]; i; i=ranked[i]) {
            ask = 0;
            now = i;
            process(a[i]);
            a[i].L = ask;
            tally[ask/100]++;
        }
    }
    printf("thresholds");
    for (int d=0; d<8; d++) printf(" %d",tally[d]);
    puts("");
}

int main(void) {
    setbuf(stdout,0);
    prepare();
    int cnt=0;
    for (int i=0; i<169; i++) if (map[i]>1 && map[i]<86) cnt++;
    // The proposed equality case must pass Lean's separate Tight test.
    target = (bit(cnt)-1) & ~(bit(indexOf[103])|bit(indexOf[153])|bit(indexOf[167]));
    forward(COARSE);
    threshold();
    forward(REFINE);
    mode = SELECT;
    best = -2000;
    now = 0;
    consider((State){0},around[START],0,TOP);
    printf("selected %d detailed %d best %d by digs [%d %d %d %d %d]\n",
           total,detailed,best,visits[0],visits[1],visits[2],visits[3],visits[4]);
    assert(best==13);
    mode = WRITE;
    FILE *book = fopen("rows.dat","wb");
    ref = fopen("links.dat","wb");
    if (!book || !ref) return 1;
    State top = {.x=bit(cnt)-1,.w=WALLS,.m=bit(NM)-1,.L=TOP};
    emit(book,top,0,0);
    for (int k=1; k<=total; k++) {
        now = byId[k];
        emit(book,a[now],now>fixed,ftell(ref));
        process(a[now]);
    }
    printf("tables: %d rows, %lld checks beyond row 0, %lld local, %lld global, %lld indexed\n",
           total+1,edges,selves,tops,links);
    printf("bytes: rows %ld links %ld\n",ftell(book),ftell(ref));
    if (fclose(ref) || fclose(book)) return 1;
    return 0;
}
