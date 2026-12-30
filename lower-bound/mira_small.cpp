// g++ -O3 -std=c++20 mira_small.cpp -o mira_small
// Exhaustive simple graph check, n <= 10. Standard library only.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_set>
using namespace std;
using U = unsigned long long;
int bit(int m){return countr_zero((unsigned)m);}
int cnt(int m){return popcount((unsigned)m);}
int adj[10],n;
int sizeOf(int mask,int s){int q=0;while(s){int u=bit(s);s&=s-1;q|=adj[u];}return q&mask;}
bool connected(){
    int s=1;
    for(;;){int q=s|sizeOf((1<<n)-1,s);if(q==s)return cnt(q)==n;s=q;}
}
// Generate a relabelling-invariant code. Start with one colour. Refine
// by the old colour and counts of neighbours in every colour class.
// Branch over every order inside ties, skipping interchangeable twins.
int colour[10],ord[10],pos[10];
U best;
void arrange(int j,int left,U code){
    if(j==n){best=min(best,code);return;}
    int pool=left;
    while(pool){
        int u=bit(pool);pool&=pool-1;
        if(colour[u]!=pos[j])continue;
        int was=left&((1<<u)-1);
        bool skip=false;
        while(was){
            int v=bit(was);was&=was-1;
            if(colour[u]==colour[v] && !((adj[u]^adj[v])&~((1<<u)|(1<<v)))){skip=true;break;}
        }
        if(skip)continue;
        U c=code;
        for(int i=0;i<j;++i)c=(c<<1)|((adj[u]>>ord[i])&1);
        ord[j]=u;
        arrange(j+1,left^(1<<u),c);
    }
}
U canon(){
    fill_n(colour,n,0);
    int parts=1;
    for(;;){
        U val[10],sorted[10];
        for(int j=0;j<n;++j){
            U q=U(colour[j])<<40;
            for(int s=adj[j];s;s&=s-1)q+=1ULL<<(4*colour[bit(s)]);
            val[j]=sorted[j]=q;
        }
        sort(sorted,sorted+n);
        int k=unique(sorted,sorted+n)-sorted;
        for(int i=0;i<n;++i)colour[i]=pos[i]=int(lower_bound(sorted,sorted+k,val[i])-sorted);
        if(k==parts)break;
        parts=k;
    }
    sort(pos,pos+n);best=~0ULL;
    arrange(0,(1<<n)-1,0);return best;
}
constexpr long long D=2835;
using Poly=array<long long,6>;
Poly dp[1024],pairTerm[10][10],base;
int stamp[1024],epoch;
const int wt[6]={0,0,-1890,-756,-306,-124}; // D times the full cycle contribution

// A coefficient with index j multiplies x^(order-2j). Each array is scaled by D.
void add(Poly& out,const Poly& in,int shift,long long w){
    for(int j=0;j+shift<=5;++j)out[j+shift]+=in[j]*w/D;
}
const Poly& F(int mask);
void walk(int rem,int u,int first,int length){
    if(length>=4 && length%2==0){
        int j=length/2;
        if(u>first)add(pairTerm[first][u],F(rem),j,wt[j]);
    }
    for(int s=adj[u]&rem;s;s&=s-1){
        int v=bit(s);walk(rem^(1<<v),v,first,length+1);
    }
}
// In a recursive call close the cycle only if the endpoint sees its root.
void closedWalk(int rem,int u,int first,int root,int length,Poly& out){
    if(length>=4 && length%2==0 && u>first && (adj[u]&(1<<root)))
        add(out,F(rem),length/2,wt[length/2]);
    for(int s=adj[u]&rem;s;s&=s-1){
        int v=bit(s);closedWalk(rem^(1<<v),v,first,root,length+1,out);
    }
}
const Poly& F(int mask){
    if(stamp[mask]==epoch)return dp[mask];
    stamp[mask]=epoch;
    Poly& out=dp[mask];
    if(!mask){out={D,0,0,0,0,0};return out;}
    int r=bit(mask),rem=mask^(1<<r);
    out=F(rem);
    for(int s=adj[r]&rem;s;s&=s-1){
        int u=bit(s),z=rem^(1<<u);
        add(out,F(z),1,-D);
        closedWalk(z,u,u,r,2,out);
    }
    return out;
}
void prepare(){
    ++epoch;
    int mask=(1<<(n-1))-1;
    base=F(mask);
    for(int i=0;i<n-1;++i){
        for(int j=i;j<n-1;++j)pairTerm[i][j]={};
        int s=mask^(1<<i);
        add(pairTerm[i][i],F(s),1,-D);
        walk(s,i,i,2);
    }
}
Poly extend(int neighbours){
    Poly p=base;
    for(int s=neighbours;s;s&=s-1){
        int i=bit(s);
        for(int t=s;t;t&=t-1){
            auto& term=pairTerm[i][bit(t)];
            for(int j=1;j<=n/2;++j)p[j]+=term[j];
        }
    }
    return p;
}
// Pseudo-remainder over a prime field. A repeated nonzero root over Qbar
// implies a nonconstant gcd modulo every prime used (fixed leading term).
bool possible(const Poly& p,int prime){
    int d=n/2;
    while(d && !p[d])--d;
    if(d<2)return false;
    Poly a={},b={};
    for(int j=0;j<=d;++j){
        a[j]=p[d-j]%prime;
        if(j)b[j-1]=j*a[j]%prime;
    }
    int e=d-1;
    while(e>0){
        for(int i=d;i>=e;--i){
            auto v=a[i];
            for(int j=0;j<i;++j)
                a[j]=(a[j]*b[e]-(j<i-e?0:v*b[j-i+e]))%prime;
        }
        a.swap(b);d=e;--e;
        while(e>=0 && !b[e])--e;
    }
    return e<0;
}
bool cycle(int start,int u,int len,int rem){
    if(len>=4 && len%2==0 && (adj[u]&(1<<start)))return true;
    for(int s=adj[u]&rem;s;s&=s-1){
        int v=bit(s);
        if(cycle(start,v,len+1,rem^(1<<v)))return true;
    }
    return false;
}
bool hasEven(){
    for(int i=0;i<n;++i)if(cycle(i,i,1,(1<<n)-(2<<i)))return true;
    return false;
}
int main(){
    vector<U> prev{0};
    for(n=2;n<=10;++n){
        unordered_set<U> reps,hits;
        long long tested=0;
        for(U g:prev){
            int k=(n-1)*(n-2)/2;
            fill_n(adj,10,0);
            for(int i=0;i<n-1;++i)for(int j=0;j<i;++j)
                if((g>>(--k))&1){adj[i]|=1<<j;adj[j]|=1<<i;}
            int d=99,low=0;
            for(int i=0;i<n-1;++i)d=min(d,cnt(adj[i]));
            for(int i=0;i<n-1;++i)if(cnt(adj[i])==d)low|=1<<i;
            prepare();
            for(int s=0;s<(1<<(n-1));++s){
                if(cnt(s)>d+1 || (cnt(s)>d && (s&low)!=low))continue;
                adj[n-1]=s;
                for(int i=0;i<n-1;++i)adj[i]=(adj[i]&((1<<(n-1))-1))|(((s>>i)&1)<<(n-1));
                if(n<10 && !reps.insert(canon()).second)continue;
                if(!s || !connected())continue;
                ++tested;
                auto p=extend(s);
                if(!possible(p,1000000007) || !possible(p,1000000009) || !hasEven())continue;
                auto code=canon();
                if(!hits.insert(code).second)continue;
                cout<<"candidate n="<<n<<" code="<<code<<" coefficients *2835:";
                for(auto v:p)cout<<" "<<v;
                cout<<" edges:";
                for(int i=0;i<n;++i)for(int j=0;j<i;++j)if((adj[i]>>j)&1)cout<<" "<<j<<"-"<<i;
                cout<<endl;
            }
        }
        cout<<"n="<<n<<" generated="<<reps.size()<<" connected tests="<<tested<<" candidates="<<hits.size()<<endl;
        prev.assign(reps.begin(),reps.end());
    }
}
