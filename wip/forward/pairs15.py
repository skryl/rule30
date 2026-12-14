def code(f):
 return sum((x+2*y)<<(2*(a+2*b))for a in range(2)for b in range(2)for x,y in [f(a,b)])
def make(f,x):
 return code(lambda a,b:f(a,b,x))
updates=[
('writeA',lambda a,b,x:(x,b)),
('writeB',lambda a,b,x:(a,x)),
('swapIn',lambda a,b,x:(b,x)),
('queue',lambda a,b,x:(x,a)),
('rule',lambda a,b,x:(b,a^(b|x))),
('nn',lambda a,b,x:(b,a^(b&x))),
('toggleA',lambda a,b,x:(a^x,b)),
('toggleB',lambda a,b,x:(a,b^x)),
('enableA',lambda a,b,x:(a^(b&x),b)),
('enableB',lambda a,b,x:(a,b^(a&x))),
('nandA',lambda a,b,x:(1-(a&b) if x else a,b)),
('nandB',lambda a,b,x:(a,1-(a&b) if x else b)),
('control',lambda a,b,x:(a,1-(a&b))if x else(a^b,b)),
('shiftN',lambda a,b,x:(b,1-(a&b))if x else(a,b)),
('cycle',lambda a,b,x:(b,a^x))]
def entries():
 for name,f in updates:
  a,b=make(f,0),make(f,1)
  yield name,a,b
if __name__=='__main__':
 for t in entries():print(t)
