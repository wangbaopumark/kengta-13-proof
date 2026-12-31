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

// clang-format off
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
// clang-format on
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
