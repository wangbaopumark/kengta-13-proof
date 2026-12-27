// C11, GCC or Clang. Compile with -O3. No external libraries or input files.
// All indices are zero-based. Position = 13*y+x. Each bit denotes one cell.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
typedef uint64_t Bits;
#define bit(i) (UINT64_C(1)<<(i))
#define pop(x) __builtin_popcountll(x)
static int take(Bits *x) {
    int i=__builtin_ctzll(*x);
    *x &= *x-1;
    return i;
}

static const int map[169]={
27,32,205,0,1,86,90,229,86,1,27,49,28,
1,1,0,0,1,1,86,245,32,29,1,209,1,
34,0,217,0,47,1,27,1,221,0,0,0,31,
0,1,1,1,1,1,27,1,47,1,202,0,1,
221,226,28,27,1,33,211,0,1,1,0,1,28,
31,0,1,1,1,1,1,0,1,210,27,209,32,
28,203,0,226,32,49,1,205,0,32,1,29,1,
1,1,1,209,1,1,1,0,1,1,1,226,27,
210,27,1,32,29,1,47,0,28,1,1,0,1,
32,1,0,221,1,1,1,1,1,0,0,0,0,
49,205,0,0,203,0,45,202,0,0,210,0,0,
1,0,1,1,47,27,49,1,226,1,28,1,1,
27,202,0,31,1,1,0,1,49,32,217,31,0,
};
enum { START=162, BLACK=7, RED=20, NM=25, NW=61 };
typedef struct { Bits items, walls, enemies; } Reach;
static Reach around[169];
static int monster[NM],wall[NW],indexOf[169],redIndex;
static Bits kind[50];
static int seen[169],epoch;

// Flood only plain terrain and collectible cells, stopping at the frontier.
// The origin itself (start or a cleared obstacle) is already open.
static void visit(int p,int origin,Reach *r) {
    if (seen[p]==epoch) return;
    seen[p]=epoch;
    int v=map[p];
    if (p!=origin) {
        if (v==86 || v==90 || v==229) return;
        if (v==1) { r->walls |= bit(indexOf[p]); return; }
        if (v>=200) { r->enemies |= bit(indexOf[p]); return; }
        if (v) r->items |= bit(indexOf[p]);
    }
    if (p>=13) visit(p-13,origin,r);
    if (p<156) visit(p+13,origin,r);
    if (p%13) visit(p-1,origin,r);
    if (p%13!=12) visit(p+1,origin,r);
}
static Reach join(Reach a,Reach b) {
    return (Reach){a.items|b.items,a.walls|b.walls,a.enemies|b.enemies};
}
static Reach extend(Reach r,Bits set,const int *cells) {
    while(set) r=join(r,around[cells[take(&set)]]);
    return r;
}
static int income(Bits x) {
    return 200+25*pop(x&kind[31])+75*pop(x&kind[32])
              +18*pop(x&kind[33])+178*pop(x&kind[34]);
}
static void prepare(void) {
    int m=0,w=0,n=0;
    for (int p=0;p<169;p++) {
        int v=map[p];
        if (v==1) { assert(w<NW); wall[w]=p; indexOf[p]=w++; }
        else if (v>=200 && v!=229) {
            assert(m<NM); monster[m]=p; indexOf[p]=m++;
        } else if (v && v<86) {
            assert(v<50 && n<64); kind[v]|=bit(n); indexOf[p]=n++;
        }
    }
    assert(m==NM && w==NW && map[RED]==245 && map[BLACK]==229);
    assert(map[6]==90 && map[5]==86 && map[8]==86 && map[19]==86);
    assert(pop(kind[27])==10 && pop(kind[28])==6 && pop(kind[29])==3);
    assert(pop(kind[47])==4 && pop(kind[49])==5 && income(UINT64_MAX)==1096);
    redIndex=indexOf[RED];
    for (int p=0;p<169;p++) if (p==START || map[p]==1 || (map[p]>=200 && p!=BLACK)) {
        epoch++; visit(p,p,&around[p]);
    }
}
static int positive(int x) { return x>0?x:0; }
// Optimistic damage. a,d include ALL accessible red and blue gems.
// s is shield in HP units, h is hatred. Impossible hits cost more than all HP.
static int loss(int v,int a,int d,int s,int h) {
    int raw;
    switch(v) {
    case 202: raw=(54/(a-5))*(21-d); break;
    case 203: raw=(25/(a-6))*(18-d); break;
    case 205: if(a<=12) return 9999;
              raw=(64/(a-12))*8; break;
    case 209: raw=(27/(a-5))*2*(83-d); break;
    case 210: case 211:
        raw=9999;
        for (int delta=1;delta<=a-10;delta++) {
            int cost=((v==210?99:124)/delta)*delta;
            if(cost<raw) raw=cost;
        }
        break;
    case 217: raw=27*(20-d); break;
    case 221: return (69/(a-8))*(24-d)+2*s+h;
    case 226: raw=(1+69/a)*2*(30-d); break;
    case 245: if(a<=18) return 9999;
              raw=(87/(a-18))*positive(15-d); break;
    case 229: raw=(99/(a-11))*(49-d); break;
    default: abort();
    }
    return positive(raw-s);
}

// Same wall set is implicit. For equal killed masks, smaller is better
// in all four other fields. Store exact masks, no probabilistic hashing.
typedef struct {
    uint32_t killed;
    int spent, bombs, hate, shieldCount;
} Label;
typedef struct { Label *data; int size,capacity; } List;
static void append(List *v,Label x) {
    if (v->size==v->capacity) {
        v->capacity=v->capacity?2*v->capacity:8;
        v->data=realloc(v->data,sizeof(Label)*v->capacity);
        if(!v->data) abort();
    }
    v->data[v->size++]=x;
}
static int dominates(Label x,Label y) {
    return x.spent<=y.spent && x.bombs<=y.bombs &&
           x.hate<=y.hate && x.shieldCount<=y.shieldCount;
}
// Each bucket holds labels of one monster subset in the current wall plan.
// Buckets are reused only after the whole plan is finished.
static int bucket[1u<<NM];
static List *pool;
static int used,capacity;
static List masks[NM+1];
static void insert(Label x) {
    int id=bucket[x.killed];
    if (!id) {
        id=++used;
        if (id>=capacity) {
            int old=capacity;
            capacity=old?2*old:256;
            pool=realloc(pool,sizeof(List)*capacity);
            if(!pool) abort();
            for(int i=old;i<capacity;i++) pool[i]=(List){0};
        }
        bucket[x.killed]=id;
        pool[id].size=0;
        append(&masks[pop(x.killed)],x);
    }
    List *v=&pool[id];
    for(int i=0;i<v->size;i++) if(dominates(v->data[i],x)) return;
    for(int i=v->size-1;i>=0;i--)
        if(dominates(x,v->data[i])) v->data[i]=v->data[--v->size];
    append(v,x);
}

// For each plan with <=3 walls keep all labels able to pay for one more dig.
// Encode its ascending list of indices in base 62, digits 1..61.
static List ready[62*62*62];
static int code(Bits w) {
    int key=0;
    while(w) key=62*key+1+take(&w);
    return key;
}
static long long plans,labels,finals,ties;
static int best[21];
static void process(Bits w,int n) {
    plans++; used=0;
    Reach base=extend(around[START],w,wall);
    if(!n) insert((Label){0});
    // Try every possible last wall. Test adjacency BEFORE opening it.
    for(Bits u=w;u;) {
        int i=take(&u);
        Bits prev=w^bit(i);
        List v=ready[code(prev)];
        Reach before=extend(around[START],prev,wall);
        for(int j=0;j<v.size;j++) {
            Label x=v.data[j];
            if(extend(before,x.killed,monster).walls&bit(i)) insert(x);
        }
    }
    List *save=n<4?&ready[code(w)]:NULL;
    for(int t=0;t<=NM;t++) {
        for(int j=0;j<masks[t].size;j++) {
            uint32_t k=masks[t].data[j].killed;
            List v=pool[bucket[k]]; // copy: pool may move, v.data stays fixed
            bucket[k]=0;
            Reach r=extend(base,k,monster);
            Bits x=r.items;
            int a=10+pop(x&kind[27]),d=10+pop(x&kind[28]),q=pop(x&kind[29]);
            int hp=income(x),nb=pop(x&kind[49]),np=pop(x&kind[47]);
            for(int l=0;l<v.size;l++) {
                Label s=v.data[l]; labels++;
                if(k&bit(redIndex)) {
                    assert(a>=19);
                    int z=hp-s.spent-loss(229,a,d,10*q,0);
                    finals++;
                    if(z>best[a]) best[a]=z;
                    if(z>=13) {
                        ties++;
                        printf("score=%d W=%llx K=%x H=%d L=%d A=%d D=%d Q=%d\n",
                            z,(unsigned long long)w,k,hp,s.spent,a,d,q);
                    }
                }
                if(save && np>n) append(save,s);
                for(Bits f=r.enemies&~(Bits)k;f;) {
                    int i=take(&f),e=map[monster[i]];
                    Label y=s; y.killed|=bit(i);
                    if(e!=245 && s.bombs<nb) {
                        y.bombs++; insert(y); y.bombs--;
                    }
                    y.hate=(e==221?s.hate/2:s.hate)+2;
                    for(int b=s.shieldCount;b<=q;b++) {
                        y.spent=s.spent+loss(e,a,d,10*b,s.hate);
                        y.shieldCount=b;
                        if(y.spent<hp) insert(y);
                    }
                }
            }
        }
        masks[t].size=0;
    }
}
static void choose(Bits w,int start,int left,int n) {
    if(!left) {process(w,n);return;}
    for(int i=start;i<=NW-left;i++) choose(w|bit(i),i+1,left-1,n);
}
int main(void) {
    prepare();
    for(int n=0;n<=4;n++) {
        plans=labels=finals=ties=0;
        best[19]=best[20]=-9999;
        choose(0,0,n,n);
        printf("digs=%d plans=%lld labels=%lld redCleared=%lld A19=%d A20=%d ge13=%lld\n",
            n,plans,labels,finals,best[19],best[20],ties);
        fflush(stdout);
        if(best[19]>13 || best[20]>13) return 1;
    }
    return 0;
}
