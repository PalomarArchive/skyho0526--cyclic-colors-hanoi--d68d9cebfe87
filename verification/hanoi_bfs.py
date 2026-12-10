# 순환 색상 하노이 (문제 진술의 규칙 그대로) 너비 우선 탐색: 최소 이동 수와 주장된 공식 비교
import math, sys
from collections import deque
def x(k): return round(((1+math.sqrt(3))**k-(1-math.sqrt(3))**k)/(2*math.sqrt(3)))
def formula(n,j):
    if j==1: return x(n+1)-1
    if j==0: return 3 if n==1 else 2*x(n)+x(n-1)+1
    return 2 if n==1 else 2*x(n)+3
def bfs(n):
    start=tuple((0,0) for _ in range(n))   # 원반 0 이 가장 작다
    dist={start:0}; q=deque([start]); best={}
    while q:
        s=q.popleft(); d=dist[s]
        if all(p==2 for p,_ in s) and len({c for _,c in s})==1:
            j=s[0][1]
            if j not in best: best[j]=d
            if len(best)==3: break
        top={}
        for i,(p,c) in enumerate(s):
            if p not in top: top[p]=i          # 가장 작은 인덱스 = 맨 위
        for p,i in top.items():
            c2=(s[i][1]+1)%3
            for r in range(3):
                if r==p: continue
                if r in top:
                    t=top[r]
                    if not (t>i and s[t][1]==c2): continue
                ns=list(s); ns[i]=(r,c2); ns=tuple(ns)
                if ns not in dist: dist[ns]=d+1; q.append(ns)
    return best
for n in range(1,int(sys.argv[1])+1):
    b=bfs(n)
    print(n,{j:(b.get(j),formula(n,j)) for j in (0,1,2)},"일치" if all(b.get(j)==formula(n,j) for j in (0,1,2)) else "불일치",flush=True)
