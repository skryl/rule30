import Rule30.TwoReachHighProgram

/-!
A six-label feedback circuit. A positive X restores itself, and a
zero X debits Y. Then a positive Y restores itself, and a zero Y
credits X. Thus each pair chooses the arithmetic of the next one.
-/
namespace Rule30.Two.Reach.High.Feedback
open Ray (State Table)
open Pair (twice atStart)
open Register (Reg)

def table : Table 5 := fun q =>
  if q=0 then .decX 1 2 else if q=1 then .incX 3 else if q=2 then .decY 3 3
  else if q=3 then .decY 4 5 else if q=4 then .incY 0 else .incX 0

def a (x y : Nat) : State 5 := ⟨0,x,y⟩
def b (x y : Nat) : State 5 := ⟨3,x,y⟩

theorem debit (x y : Nat) : twice table (a x y)=b x (if x=0 then y-1 else y) := by
  cases x
  · cases y <;> rfl
  rfl

theorem credit (x y : Nat) : twice table (b x y)=a (if y=0 then x+1 else x) y := by
  cases y <;> rfl

def start (y : Nat) := a 0 y

def before (y k : Nat) := a (k+1-y) (y-k)
def between (y k : Nat) := b (k+1-y) (y-k-1)

theorem first (y k : Nat) : twice table (before y k)=between y k := by
  rw [before,between,debit]
  split
  · rfl
  congr 1
  omega

theorem second (y k : Nat) : twice table (between y k)=before y (k+1) := by
  rw [between,before,credit]
  split <;> congr 1 <;> omega

theorem next (s : State 5) (n : Nat) :
    atStart table s (n+1)=twice table (atStart table s n) :=
  Pair.advance table s n

theorem cycle (y k : Nat) (h : 0<y) :
    atStart table (start y) (2*k)=before y k := by
  induction k with
  | zero =>
    change a 0 y=a (0+1-y) (y-0)
    rw [show 0+1-y=0 by omega,Nat.sub_zero]
  | succ k ih => rw [Nat.mul_succ,next,next,ih,first,second]

theorem turn (y k : Nat) (h : 0<y) :
    atStart table (start y) (2*k+1)=between y k := by
  rw [next,cycle y k h,first]

def inlet (t d : Nat) := start (t+d)

theorem before_sites (t d k : Nat) (h : 0<t) :
    let x := sample t table (inlet t d) (2*k)
    x 7=decide (2*t+d≤k+1) ∧ x 4=decide (k≤d) := by
  have r := physical t table (start (t+d)) (2*k)
  rw [cycle _ _ (by omega)] at r
  unfold inlet
  dsimp only
  rw [r.1,r.2,before,a,flag,flag,decide_eq_decide,decide_eq_decide]
  simp only
  omega

theorem between_sites (t d k : Nat) (h : 0<t) :
    let x := sample t table (inlet t d) (2*k+1)
    x 7=decide (2*t+d≤k+1) ∧ x 4=decide (k<d) := by
  have r := physical t table (start (t+d)) (2*k+1)
  rw [turn _ _ (by omega)] at r
  unfold inlet
  dsimp only
  rw [r.1,r.2,between,b,flag,flag,decide_eq_decide,decide_eq_decide]
  simp only
  omega

/-- Once both high flags are set, the two selected positive paths
restore their respective inputs. No future class correction is
needed even if the stored classes refer to a different orbit. -/
theorem lock (t : Nat) (s : State 5) (h : 0<t) (q : s.pc=0 ∨ s.pc=3) :
    update t table (tag t s) 3=3 := by
  let x := lift t (tag t s/5%5) true
  let y := lift t (tag t s%5) true
  have u : t≤x := by unfold x;change t≤t+_;omega
  have v : t≤y := by unfold y;change t≤t+_;omega
  have w : toy 5 t (tag t s) 3=⟨s.pc,x,y⟩ := by
    have g := small t s.x
    have f := small t s.y
    have a : tag t s/25=s.pc.val := by unfold tag;omega
    unfold toy
    congr 1
    apply Fin.ext
    exact (congrArg (·%6) a).trans (Nat.mod_eq_of_lt s.pc.isLt)
  rw [update,w]
  rcases q with z|z
  · rw [z,show twice table ⟨0,x,y⟩=b x y from (debit x y).trans
      (by rw [if_neg (by omega)])]
    apply Fin.ext
    simp [code,b,flag,u,v]
  rw [z,show twice table ⟨3,x,y⟩=a x y from (credit x y).trans
    (by rw [if_neg (by omega)])]
  apply Fin.ext
  simp [code,a,flag,u,v]

theorem label (y j : Nat) (h : 0<y) :
    (atStart table (start y) j).pc=0 ∨ (atStart table (start y) j).pc=3 := by
  by_cases u : j%2=0
  · rw [show j=2*(j/2) by omega,cycle _ _ h]
    exact Or.inl rfl
  rw [show j=2*(j/2)+1 by omega,turn _ _ h]
  exact Or.inr rfl

theorem locked (t d i n : Nat) (h : 0<t) :
    Register.state (suffix t table (inlet t d) i) 3 (base 5 n)=3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have w : base 5 (n+1)=base 5 n+fields 5 := Nat.mul_succ _ _
    rw [w,shift,block,ih,aim]
    exact lock t _ h (label _ _ (by omega : 0<t+d))

theorem entry (t d k : Nat) (h : 0<t) (a : k≤d) :
    code t (atStart table (inlet t d) (2*k))=2 := by
  rw [inlet,cycle _ _ (by omega)]
  apply Fin.ext
  simp only [code,before,Feedback.a,flag,decide_eq_true (show t≤t+d-k by omega),
    decide_eq_false (show ¬t≤k+1-(t+d) by omega)]
  rfl

theorem persistent (t d k : Nat) (h : 0<t) (a : k≤d) {n : Nat} (g : 0<n) :
    Register.decode (after t table (inlet t d) (2*k) n)=3 := by
  rw [changed _ _ _ _ g,entry _ _ _ h a,show Register.swap 2=3 by rfl]
  exact locked _ _ _ _ h

theorem raw (t d k : Nat) (h : 0<t) (a : k≤d) {n : Nat} (g : 0<n) :
    let u := after t table (inlet t d) (2*k) n
    u 7=true ∧ u 4=true := by
  have e := persistent t d k h a g
  let u := after t table (inlet t d) (2*k) n
  change Register.decode u=3 at e
  change u 7=true ∧ u 4=true
  have f := congrArg Fin.val e
  simp only [Register.decode,show (3:Reg).val=3 by rfl] at f
  cases l : u 7 <;> cases r : u 4 <;> simp [l,r] at f ⊢

/-- After a single site-7 intervention at any of the first d+1
opportunities, both high flags are retained. At pair 2d+1 both
ordinary bits have gone low. -/
theorem delayed (t d k : Nat) (h : 0<t) (a : k≤d) :
    let x := sample t table (inlet t d) (2*d+1)
    let u := after t table (inlet t d) (2*k) (2*(d-k)+1)
    x 7=false ∧ x 4=false ∧ u 7=true ∧ u 4=true := by
  have z := between_sites t d d h
  dsimp only at z ⊢
  rw [z.1,z.2,decide_eq_false (by omega),decide_eq_false (by omega)]
  exact ⟨rfl,rfl,raw t d k h a (Nat.succ_pos _)⟩

end Rule30.Two.Reach.High.Feedback
