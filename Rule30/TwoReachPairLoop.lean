import Rule30.TwoReachPairEdit

/-!
Repeated causal control of a later arithmetic instruction. With
X initially zero or one, DEC X selects INC X on zero and INC Y
on positive. A one-site intervention reverses all future choices.
-/
namespace Rule30.Two.Reach.Pair.Loop
open Ray (Table State)
open Register (Reg swap decode)

def table : Table 2 := fun q =>
  if q=0 then .decX 1 2 else if q=1 then .incY 0 else .incX 0

def init (b y : Nat) : State 2 := ⟨0,b,2+y⟩

def path (b y n : Nat) := init ((b+n)%2) (y+(b+n)/2)

theorem move (b y n : Nat) : twice table (path b y n)=path b y (n+1) := by
  rw [twice,path,path,init,init]
  by_cases h : (b+n)%2=0
  · simp [step,table,h]
    omega
  simp [step,table,h]
  omega

theorem law (b y n : Nat) (h : b<2) : atStart table (init b y) n=path b y n := by
  induction n with
  | zero =>
    change init b y=path b y 0
    rw [path,Nat.add_zero,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.add_zero]
  | succ n ih => rw [atStart,advance,←move];exact congrArg (twice table) ih

theorem same (b y n : Nat) (h : b<2) : aim table (init b y) n=2 := by
  rw [aim,law b y n h]
  simp only [tag,path,init,bit,show (0:Ray.Label 2).val=0 by rfl,
    if_pos (show (b+n)%2<2 by omega),if_neg (show ¬2+(y+(b+n)/2)<2 by omega)]

def start := init 0 1
def other (k : Nat) := init 1 (1+2*k)

theorem compatible (k : Nat) : Compatible table start (4*k) (other k) := by
  constructor
  · rw [start,other,law _ _ _ (by decide)]
    have a : low (init 1 (1+2*k))=3 := by apply Fin.ext;simp [low,init]
    have b : low (path 0 1 (4*k))=2 := by apply Fin.ext;simp [low,path,init];omega
    rw [a,b];rfl
  intro n
  rw [start,other,same _ _ _ (by decide),same _ _ _ (by decide)]

theorem ordinary (k n : Nat) :
    parity start.pc (input table start) (4*k+n)=low (path 0 (1+2*k) n) := by
  rw [carried,start,law _ _ _ (by decide)]
  congr 1
  unfold path
  congr 1 <;> omega

theorem redirected (k n : Nat) (h : 0<n) :
    decode (after table start (4*k) (base 2 n))=low (path 1 (1+2*k) n) := by
  rw [alternate (compatible k) h,other,law _ _ _ (by decide)]

private theorem digits (s : State 2) :
    (low s).val%2=s.x%2 ∧ (low s).val/2=s.y%2 := by
  simp only [low]
  omega

/-- Every later X bit differs. The Y bit differs exactly after an
odd number of pairs. Thus the branch choice affects the other
register at arbitrarily late dates. -/
theorem influence (k n : Nat) (h : 0<n) :
    let a := parity start.pc (input table start) (4*k+n)
    let b := decode (after table start (4*k) (base 2 n))
    a.val%2≠b.val%2 ∧ (a.val/2≠b.val/2 ↔ n%2=1) := by
  rw [ordinary,redirected k n h]
  dsimp only
  rw [(digits _).1,(digits _).1,(digits _).2,(digits _).2]
  unfold path init
  simp only
  omega

theorem opposite (k n : Nat) :
    (step table (atStart table start (4*k+n))).pc≠
      (step table (atStart table (other k) n)).pc := by
  rw [start,other,law _ _ _ (by decide),law _ _ _ (by decide)]
  by_cases h : n%2=0
  · simp [step,path,init,table,show (4*k+n)%2=0 by omega,show (1+n)%2≠0 by omega]
  simp [step,path,init,table,show (4*k+n)%2≠0 by omega,show (1+n)%2=0 by omega]

end Rule30.Two.Reach.Pair.Loop
