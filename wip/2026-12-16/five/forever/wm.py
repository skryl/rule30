def sweep(p,w,rev=False):
 r=[]
 for a in w:
  d=int(a)
  if d==3:p=(p+(-1 if rev else 1))%5
  elif d==4:r.extend([(p+(3 if rev else 2))%5,(p+(2 if rev else 3))%5])
  else:r.append((p+[0,2,1][d])%5)
 return p,''.join(map(str,r))
def act(S,w,rev=False):
 a=[]
 for p in S:
  p,w=sweep(int(p),w,rev);a.append(str(p))
 return ''.join(a),w
def send(S):return S[-1]+S[:-1]
routes=['2244441444444444444414','344444443434442302224234444444444414','32444440041400122411441344444444334']
if __name__=='__main__':
 for S in routes:
  print(S,send(S))
  for d in '01234': print(d,act(S,d,True),act(send(S),d))
