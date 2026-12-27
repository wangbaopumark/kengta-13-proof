// Verifies a finite inductive cover. Does not insert or improve any label.
#include "rules.h"
#ifdef BROWSER
#define fprintf(...) ((void)0)
#define exit(x) __builtin_trap()
#endif
#define CAP (1u<<23)
typedef struct { Bits w; uint64_t code; int next; } Row;
static int heads[CAP],count;
static Row *rows;
static long long obligations,byPrice,byLock,byCover,byEnd;
static int maxOutside=-9999,lowCut=9999;
static int key(Bits w,uint32_t k) {
    return ((w*UINT64_C(0x9e3779b97f4a7c15) +
             k*UINT64_C(0x243f6a8885a308d3))>>41);
}
static Label unpack(Bits z) {
    return (Label){z>>21,(z>>11)&1023,(z>>8)&7,(z>>2)&63,z&3};
}
static void require(int yes,const char *why) {
    if(!yes){fprintf(stderr,"FAILED %s\n",why);exit(1);}
}
static void covers(Bits w,Reach r,Label s) {
    obligations++;
    if(endgame(w,s)){
        byEnd++;
        if(s.spent<lowCut)lowCut=s.spent;
        return;
    }
    for(int i=heads[key(w,s.killed)];i;i=rows[i].next) {
        if(rows[i].w!=w) continue;
        Label u=unpack(rows[i].code);
        if(u.killed==s.killed && u.spent<=s.spent && u.bombs<=s.bombs &&
           u.hate<=s.hate && u.shieldCount<=s.shieldCount) {
            byCover++; return;
        }
    }
    if(expensive(r.items,pop(w),s)){byPrice++;return;}
    if(stuck(r,pop(w),s)){byLock++;return;}
    fprintf(stderr,"Uncovered W=%llx K=%x L=%d b=%d h=%d m=%d\n",
        (unsigned long long)w,s.killed,s.spent,s.bombs,s.hate,s.shieldCount);
    exit(1);
}
static void check(Bits w, Label s) {
    int n=pop(w);
    require((w>>NW)==0 && n<=4 && (s.killed>>NM)==0,"mask");
    Reach r=extend(extend(around[START],w,wall),s.killed,monster);
    Bits x=r.items;
    int a=10+pop(x&kind[27]),d=10+pop(x&kind[28]),q=pop(x&kind[29]);
    int hp=income(x),nb=pop(x&kind[49]),np=pop(x&kind[47]);
    require(s.spent<hp && s.bombs<=nb && n<=np && s.shieldCount<=q,"inventory");
    if(s.killed&bit(redIndex)) {
        require(a>=19,"red");
        int z=hp-s.spent-loss(229,a,d,10*q,0);
        if(z>maxOutside) maxOutside=z;
        require(z<13,"outside the cut");
    }
    if(n<np) for(Bits f=r.walls&~w;f;) {
        int i=take(&f);
        covers(w|bit(i),join(r,around[wall[i]]),s);
    }
    for(Bits f=r.enemies&~(Bits)s.killed;f;) {
        int i=take(&f),e=map[monster[i]];
        Reach next=join(r,around[monster[i]]);
        Label y=s; y.killed|=bit(i);
        if(e!=245 && s.bombs<nb) {
            y.bombs++;covers(w,next,y);y.bombs--;
        }
        y.hate=(e==221?s.hate/2:s.hate)+2;
        for(int b=s.shieldCount;b<=q;b++) {
            y.spent=s.spent+loss(e,a,d,10*b,s.hate);
            y.shieldCount=b;
            if(y.spent<hp) covers(w,next,y);
        }
    }
}
#ifndef BROWSER
int main(int argc,char **argv) {
    prepare();
    FILE *fp=fopen(argc==1?"proof.bin":argv[1],"rb");
    require(fp!=NULL,"open proof");
    require(fseek(fp,0,SEEK_END)==0,"seek");
    long bytes=ftell(fp);
    require(bytes>=0 && !(bytes%16) && bytes<=INT32_MAX,"file size");
    rewind(fp);
    count=bytes/16;
    rows=calloc(count+1,sizeof(Row));
    require(rows!=NULL,"allocate");
    for(int i=1;i<=count;i++) {
        require(fread(&rows[i].w,8,1,fp)==1 && fread(&rows[i].code,8,1,fp)==1,"row");
        require(!(rows[i].code>>46),"encoding");
        int h=key(rows[i].w,unpack(rows[i].code).killed);
        rows[i].next=heads[h];heads[h]=i;
    }
    fclose(fp);
    covers(0,around[START],(Label){0});
    for(int i=1;i<=count;i++) check(rows[i].w,unpack(rows[i].code));
    printf("PASS rows=%d local_inequalities=%lld\n",count,obligations);
    printf("covered=%lld price=%lld locked=%lld cut=%lld\n",byCover,byPrice,byLock,byEnd);
    printf("minimum_loss_at_cut=%d highest_other_unclosed_terminal=%d\n",lowCut,maxOutside);
}


#else
// Same row test as above. One new WebAssembly instance per proof.
// Input consists of 16 byte planes, XOR-differenced along each plane.
#define NR 4161988
static unsigned char planes[16][NR];
static Row table[NR+1];
static int checked;
unsigned char *input(void) {return planes[0];}
int load(void) {
    prepare();
    count=NR;
    rows=table;
    for(int j=0;j<16;j++) {
        unsigned char v=0;
        for(int i=1;i<=NR;i++) {
            v^=planes[j][i-1];
            ((unsigned char*)&rows[i])[j]=v;
        }
    }
    for(int i=1;i<=count;i++) {
        require(!(rows[i].code>>46),"encoding");
        int h=key(rows[i].w,unpack(rows[i].code).killed);
        rows[i].next=heads[h];heads[h]=i;
    }
    covers(0,around[START],(Label){0});
    return count;
}
int step(void) {
    int end=small(count,checked+50000);
    while(checked<end){
        int i=++checked;
        check(rows[i].w,unpack(rows[i].code));
    }
    return checked;
}
int result(int i){
    require(checked==count,"incomplete");
    switch(i) {
    case 0:return obligations;
    case 1:return byEnd;
    case 2:return lowCut;
    case 3:return maxOutside;
    default:abort();
    }
}
#endif
