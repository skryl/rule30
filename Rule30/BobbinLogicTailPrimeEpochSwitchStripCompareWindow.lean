import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompare

/-! A nine-site window stays on the periodic background until
one of the moving signals reaches it. The simultaneous encounter
has its own local configuration. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare

def copies : Nat → Word → Word
  | 0,v => v
  | n+1,v => car++copies n v

theorem units (v : Word) (n : Nat) : line n v=copies (3*n) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [line,ih,Nat.mul_succ]
    rfl

def front (s u : Bool) (v : Word) := (s && u)::u::true::v

private theorem crossing (s u : Bool) (n : Nat) (v : Word) :
    (front s u (copies (n+2) v)).drop 8=front s false (copies n v) := by
  cases s <;> rfl

theorem corridor (s : Bool) (k n : Nat) (v : Word) :
    (signal s (copies (2*k+n) v)).drop (8*k)=front s (k==0) (copies n v) := by
  induction k generalizing n with
  | zero => rw [Nat.mul_zero,Nat.zero_add];cases s <;> rfl
  | succ k ih =>
    rw [Nat.mul_succ 8 k,←List.drop_drop,show 2*(k+1)+n=2*k+(n+2) by omega,ih,crossing]
    simp

def view (s u r : Bool) : Word :=
  [s && u,u,true,false,false,false,!r,r,false]

private theorem preview (s u d : Bool) (v : Word) (n : Nat) :
    (front s u (copies n (register true d++v))).take 9=view s u (n==0) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => rfl

def visit (a b : Nat) := 6*min a b

theorem previewAt (a b : Nat) (s d : Bool) (v : Word) (k : Nat)
    (h : k≤visit a b) :
    ∃z, channel (Rule30.run (input a b s d v) (8*k)) 0
        (view s (k==6*a) (k==6*b)++z) := by
  have l : k≤6*a ∧ k≤6*b := by unfold visit at h;omega
  have g := approaching a b s d v k (by unfold distance;omega)
  rw [units,show 3*(distance a b-k)=2*(6*a-k)+(6*b-k) by unfold distance;omega] at g
  have t := corridor s (6*a-k) (6*b-k) (register true (result true d k)++store true d v k)
  have q := preview s (6*a-k==0) (result true d k) (store true d v k) (6*b-k)
  rw [←t,show (6*a-k==0)=(k==6*a) by apply Bool.eq_iff_iff.mpr;simp;omega,
    show (6*b-k==0)=(k==6*b) by apply Bool.eq_iff_iff.mpr;simp;omega] at q
  generalize signal s _=w at g q
  refine ⟨(w.drop (8*(6*a-k))).drop 9,?_⟩
  rw [←q,List.take_append_drop]
  intro j
  rw [show (0:Int)+↑j=(-48*↑a+8*↑k)+↑(8*(6*a-k)+j:Nat) by omega,g,bit_drop]

end Rule30.WriteChain.Strip.Head.Train.Compare
