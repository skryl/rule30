from pathlib import Path
w={}
for line in open('lead15.30'):
 d,n,i,r=line.split()
 assert d=='6'and n=='30'and len(r)==30
 w[int(i)]=r
assert sorted(w)==list(range(256))
for line in list(open('pairs15x.30'))+list(open('pairs15.30')):
 i,a,b,j,r=line.split();i,a,b,j=map(int,(i,a,b,j))
 if i not in (0,1,2,3,10):continue
 if (r[j]=='0')!=(i!=10):continue
 w[a]=r;w[b]=r[:j]+str(1-int(r[j]))+r[j+1:]
for a,b,j,r in [(112,53,13,'110011100001100100110001101011'),(193,188,20,'000110001101011011000010010011'),(141,156,13,'111011100001100100110001101011')]:
 assert r[j]=='0'
 w[a]=r;w[b]=r[:j]+'1'+r[j+1:]
ws=[w[i]for i in range(256)]
Path('words15.txt').write_text(''.join(z+'\n'for z in ws))
cols=[sum(int(r[j])<<i for i,r in enumerate(ws))for j in range(30)]
masks=[sum(((i>>j)&1)<<i for i in range(256))for j in range(8)]
def rom(name,z):
 return 'def '+name+' : Nat → Nat\n'+''.join('  | %d => 0x%064x\n'%(i,n)for i,n in enumerate(z))+'  | _ => 0\n'
p=Path('ready15/Rule30/DualWords.lean')
p.write_text('''import Rule30.DualCore

/-!
A list of 256 words of length 30 stored by columns. Column j has at
bit f the j-th raw site of the instruction for truth table f. Column
numbers start at the rightmost site of the word.
-/
namespace Rule30.Twin.Dual
open RingScan

'''+rom('column',cols)+'''
def word (f : Code) : Tape := fun i => (column i).testBit f.val

'''+rom('selector',masks)+'''
theorem selected (s : Pair) (f : Code) :
    (selector (2*s.index)).testBit f.val=(applyCode f s).a ∧
    (selector (2*s.index+1)).testBit f.val=(applyCode f s).b := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> revert f <;> decide +kernel

end Rule30.Twin.Dual
''')
