import Rule30.MarkerBitCycle

/-!
A single flipped site catches the bit after an unbounded delay and
turns it into the incoming register. No auxiliary marker material is
needed. Further flips behind the first 22 sites are immaterial.
-/
namespace Rule30.Marker.Bit
open RightMemory Cascade

def site (n : Nat) : Int := -9*↑(count n)-11

theorem shift (n : Nat) : site n= -12161-(Track.stride:Int)*n := by
  unfold site count Track.stride
  omega

structure Flip (x y : Row) (n : Nat) : Prop where
  before : Same x y (site n)
  head : x (site n)=(!y (site n))
  tail : ∀ i : Nat, 0<i → i<22 → x (site n-i)=y (site n-i)

variable {x y : Row} {b : Bool} {n : Nat}

private theorem bits_in : ∀ i : Fin 22, inputWord i.val=
    (if i.val=0 then !col (41+i.val) 0 else col (41+i.val) 0) := by decide +kernel

theorem Flip.payload (p : Flip x y n) (h : Ready y 0 b) (i : Nat) (hi : i<22) :
    x (site n-i)=inputWord i := by
  have e : y (site n-i)=col (41+i) 0 := by
    rw [show site n-i=0-↑(9*count n+11+i:Nat) by unfold site;omega,h.1,mod_col,
      mod_col (41+i)]
    congr 1
    unfold count
    omega
  rw [bits_in ⟨i,hi⟩]
  by_cases z : i=0
  · subst i
    simpa using p.head.trans (congrArg Bool.not (by simpa using e : y (site n)=col (41+0) 0))
  rw [if_neg z,p.tail _ (by omega) hi,e]

private theorem drive (h : Ready y 0 b) (p : Flip x y n)
    (t : Nat) (ht : t≤10*count n) (i : Int) (lo : -2≤i) (hi : i<0) :
    frame x (site n) t i=ghost t i := by
  let j := 9*(count n-t/10)+(11+i).toNat-t%10
  rw [frame,p.before.later _ _ (by omega)]
  have e : site n+↑t-i=↑(t/10:Nat)-↑j := by unfold site j;omega
  rw [e,position h,ghost,mod_col j,mod_col (9*(_-_)+_-_)]
  congr 1
  unfold j
  unfold count at *
  omega

private theorem transport (h : Ready y 0 b) (p : Flip x y n)
    (t : Nat) (ht : t≤10*count n) (i : Int) (lo : -2≤i) (hi : i<22) :
    frame x (site n) t i=train inputWord t i := by
  induction t generalizing i with
  | zero =>
    by_cases lt : i<0
    · rw [train_ghost _ _ _ lt,drive h p _ ht i lo lt]
    rw [train,if_neg lt,frame,run,Int.natCast_zero,Int.add_zero]
    have e := p.payload h i.toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega : 0≤i)] at e
  | succ t ih =>
    by_cases lt : i<0
    · rw [train_ghost _ _ _ lt,drive h p _ ht i lo lt]
    rw [train,if_neg lt,update,ih (by omega) i lo hi,ih (by omega) (i-1) (by omega) (by omega),
      ih (by omega) (i-2) (by omega) (by omega)]
    rfl

theorem Flip.arrives (p : Flip x y n) (h : Ready y 0 b) (i : Nat) (hi : i<33) :
    run x (10*count n) (↑(count n)-i)=constant.testBit i := by
  by_cases lt : i<11
  · rw [p.before.later _ _ (by unfold site;omega)]
    have cert : ∀ i : Fin 11, col i.val 0=constant.testBit i.val := by decide +kernel
    have e := (h.travel (count n)).1 i
    rw [Int.zero_add] at e
    exact e.trans (cert ⟨i,lt⟩)
  have e := transport h p (10*count n) (Nat.le_refl _) (i-11:Nat) (by omega) (by omega)
  rw [frame,last _ _ (by omega),show site n+↑(10*count n:Nat)-↑(i-11:Nat)=
    ↑(count n)-i by unfold site;omega,show 11+(i-11)=i by omega] at e
  exact e

theorem Flip.inbound (p : Flip x y n) (h : Ready y 0 b) :
    ReturnMemory.In (run x (10*count n+26)) (↑(count n)-7) (!b) := by
  rw [run_add]
  apply invert _ (p.arrives h)
  rw [ReturnMemory.Out,Center.Cycle.Member,(p.before.later _).word_eq _ (by unfold site;omega)]
  have e := Marker.out (h.travel (count n))
  rw [Int.zero_add] at e
  exact e

def seen (x : Row) (t : Nat) :=
  ∀ i : Fin 12, run x t (↑(t/10)-i.val)=constant.testBit i.val

theorem silent (h : Ready y 0 b) (t : Nat) : ¬seen y t := by
  intro a
  have e : ∀ d : Fin 10, ¬∀ i : Fin 12, col i.val d.val=constant.testBit i.val :=
    by decide +kernel
  exact e ⟨t%10,by omega⟩ (fun i => (position h _ _).symm.trans (a i))

theorem Flip.first (p : Flip x y n) (h : Ready y 0 b) :
    seen x (10*count n) ∧ ∀ t : Nat, t<10*count n → ¬seen x t := by
  constructor
  · intro i
    rw [show 10*count n/10=count n by omega]
    exact p.arrives h _ (by omega)
  intro t ht a
  by_cases near : t+1=10*count n
  · have e := a ⟨0,by decide⟩
    change run x t (↑(t/10)-↑(0:Nat))=true at e
    rw [p.before.later t _ (by unfold site;omega),position h,show t%10=9 by omega] at e
    contradiction
  apply silent h t
  intro i
  rw [←p.before.later t _ (by unfold site;omega)]
  exact a i

theorem Flip.data (p : Flip x y n) (h : Ready y 0 b) (i : Nat) (hi : i≤count n) :
    run x (10*i+2) (↑i+1)=b := by
  rw [p.before.later _ _ (by unfold site;omega)]
  simpa using h.sample i

end Rule30.Marker.Bit
