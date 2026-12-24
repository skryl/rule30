import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareSubtract

/-! A common representation for all four timer states. Read the two
nonzero tests from a single cell on successive ticks. No assumption
is made about the wake behind the moving signal. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Loop

def ready (x : Row) (a b : Nat) (d : Bool) (v : Word) :=
  agrees x (input a b true d v) (-48*↑a)

def p (x : Row) := Rule30.run x 3 4

def q (x : Row) := Rule30.run x 4 4

def frame (x : Row) (t : Nat) (i : Int) : Row := fun j => Rule30.run x t (i+j)

theorem translated (x : Row) (t n : Nat) (i j : Int) :
    Rule30.run (frame x t i) n j=Rule30.run x (t+n) (i+j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change Rule30.step (Rule30.run (frame x t i) n) j=
      Rule30.step (Rule30.run x (t+n)) (i+j)
    rw [Rule30.step,Rule30.step,ih,ih,ih,
      show i+(j-1)=i+j-1 by omega,show i+(j+1)=i+j+1 by omega]

theorem compose (x : Row) (t n : Nat) (i j : Int) :
    frame (frame x t i) n j=frame x (t+n) (i+j) := by
  funext k
  rw [frame,translated,frame,Int.add_assoc]

theorem initial (a b : Nat) (d : Bool) (v : Word) :
    ready (input a b true d v) a b d v := fun _ _ => rfl

theorem tests {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v) :
    p x=decide (0<a) ∧ q x=decide (0<b) := by
  have g := measured a b true d v 0 (Nat.zero_le _)
  rw [sample,Nat.mul_zero,Nat.zero_add,Nat.zero_add,Nat.zero_add] at g
  have f (m : Nat) : (0==6*m)=(!decide (0<m)) := by
    apply Bool.eq_iff_iff.mpr
    simp <;> omega
  rw [f a,f b] at g
  have l := congrArg (fun z => z.2.1) g
  have r := congrArg (fun z => z.2.2) g
  rw [p,q,cone h 3 4 (by omega),cone h 4 4 (by omega)]
  generalize decide (0<a)=u at l r ⊢
  generalize decide (0<b)=w at l r ⊢
  cases u <;> cases w <;> exact ⟨l,r⟩

def stages (a b k : Nat) := distance (min a k) (min b k)

def elapsed (a b k : Nat) := 8*stages a b k

def position (a b k : Nat) : Int := 16*↑(min b k)-16*↑(min a k)

def checkpoint (x : Row) (a b k : Nat) := frame x (elapsed a b k) (position a b k)

private theorem same {x y : Row} {i : Int} {v : Word} (g : channel x i v)
    (h : channel y i v) : agrees x y i := by
  intro j l
  rw [show j=i+↑(j-i).toNat by omega,g,h]

private theorem install (a b : Nat) (d : Bool) (v : Word) :
    channel (input a b true d v) (-48*↑a)
      (signal true (line (distance a b) (register true d++v))) := by
  have g := approaching a b true d v 0 (Nat.zero_le _)
  simpa only [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.mul_zero,
    Int.add_zero,Nat.sub_zero,result,store] using g

theorem boundary (a b k : Nat) :
    position a b k+ -48*↑(a-k:Nat)= -48*↑a+8*↑(stages a b k) := by
  unfold position stages distance
  omega

theorem reduced {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v)
    (k : Nat) :
    ready (checkpoint x a b k) (a-k) (b-k) d (store true d v (stages a b k)) := by
  have g := approaching a b true d v (stages a b k) (by unfold stages distance;omega)
  have evenCount : result true d (stages a b k)=d := by
    rw [parity,show stages a b k%2=0 by unfold stages distance;omega]
    cases d <;> rfl
  rw [show distance a b-stages a b k=distance (a-k) (b-k) by unfold stages distance;omega,
    evenCount] at g
  apply same _ (install _ _ _ _)
  intro j
  rw [checkpoint,frame,elapsed,←Int.add_assoc,boundary,cone h _ _ (by omega),g]

end Rule30.WriteChain.Strip.Head.Train.Compare.Loop
