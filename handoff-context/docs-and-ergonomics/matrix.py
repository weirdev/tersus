"""Independent mathematical oracle for the proposed integer rules: no compiler imports."""
from pathlib import Path
import sys

if len(sys.argv) != 2:
    raise SystemExit('Usage: python3 matrix.py NEW_OUTPUT_DIRECTORY')
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=False)
kinds={}
for sign in ['I','U']:
 for w in [8,16,32,64,128,'Size']:
  bits=64 if w=='Size' else w
  u=sign=='U'; kinds[sign+str(w)]=(0 if u else -(1<<(bits-1)),(1<<(bits-(not u)))-1,bits)
def src(n,t):return str(n)+t.lower()
positive=[]; cast=[]; nojoin=[]; runtime=[]; neg=[]
def case(cases,name,code,kind='check-pass',expected=''):
 if kind=='run-eq':expected+='\n'
 code+='\n';cases.append(f'CASE {name}\nKIND {kind}\nEXPECT {len(expected)}\n{expected}\nSOURCE {len(code)}\n{code}\nEND\n')
for a,(lo,hi,bits) in kinds.items():
 def typ(t):return {'U8':'Byte','I64':'Int'}.get(t,t)
 case(positive,a+' limits',f'affirm {a}::MIN = {src(lo,a)}; affirm {a}::MAX = {src(hi,a)}; affirm {a}::BITS = {bits}; affirm {a}::fits({src(hi,a)});')
 batch=[];answers=[]
 for b,(bl,bh,bitsb) in kinds.items():
  name=f'{a} to {b}'; ok=bl<=lo and hi<=bh
  stmt=f'fn convert(n: {a}) -> {b} {{ return n; }};'
  if ok:case(positive,name,stmt)
  else:case(neg,'implicit '+name,stmt,'check-fail','expected '+typ(b)+', got '+typ(a))
  l=max(lo,bl);h=min(hi,bh)
  stmt=f'fn convert(n: {a}) -> {b} {{ return n as {b}; }};'
  if not ok:case(cast,'unproved '+name,stmt,'proof-fail','in convert, block')
  left=src(l,a);right=src(h,a)
  for n,val in [('lo',left),('hi',right)]:batch.append(f'{n}{b} = {val}; c{n}{b} = {n}{b} as {b};')
  answers += [(f'clo{b}',l),(f'chi{b}',h)]
  if ok:batch.append(f'let w{b}: {b} = hi{b};');answers.append((f'w{b}',h))
  choices=[(w,t) for t,(x,y,w) in kinds.items() if x<=min(lo,bl) and max(hi,bh)<=y]
  code=f'fn mixed(x: {a}, y: {b}) -> Bool {{ z = x +% x; return x < y; }};'
  if not choices:case(nojoin,'no join '+name,code,'check-fail','no common lossless type')
  else:
   t=min(choices)[1];case(positive,'common type for '+name, f'fn common(x: {a}, y: {b}) -> Bool {{ v = x < y; r = x = y; return v || r; }};\nx = 1{a.lower()}; y = 2{b.lower()}; z = x + y; let u: {t} = z; affirm u = 3;')
 # Keep output compact and avoid introducing type context into evaluated expressions.
 case(runtime,'native casts and widening from '+a,'\n'.join(batch)+'\nreturn ('+', '.join(v for v,n in answers)+');','run-eq','('+', '.join(str(n) for v,n in answers)+')')
for name,cases in [('positive',positive),('narrow',cast),('implicit',neg),('nojoin',nojoin),('runtime',runtime)]:
 p = out / f'{name}.tests'
 p.write_text(''.join(cases))
 print(p, len(cases))
