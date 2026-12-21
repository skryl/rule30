import Rule30.GridRevisitMajorityTrailDenseReleaseCheck

/-!
The emitted bit is a standard M marker with arbitrary, untouched continuation. Assignments to the two late cells are separate causal tests. On the ordinary run the marker is the NOR of two independent raw inputs.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Release
set_option maxRecDepth 16000
set_option maxHeartbeats 13000000

variable {a b v z : Bool} {w k : Nat} {x s : Tape} {u : Trace}

def plate (s : Tape) := Repeat.unscan one.reverse
  (Repeat.unscan two.reverse (install three true s))

def seed (a b : Bool) (s : Tape) := Rec.concat (head a b).testBit 386 (plate s)

theorem loaded (a b : Bool) (s : Tape) :
    Window (seed a b s) 0 386 (head a b).testBit := by
  intro i l
  rw [Nat.zero_add,seed,Rec.concat,if_pos l]

theorem progress (p : Window x 0 386 w.testBit) (k : Nat) :
    Window (steps x k) 0 386 (walk k w).testBit := by
  induction k generalizing x w with
  | zero => exact p
  | succ k ih =>
    rw [walk,Nat.add_comm k 1,steps_add]
    exact ih (Twin.move (l:=384) p)

theorem assigned (p : Window x 0 386 w.testBit) (k : Nat) (v : Bool) :
    Window (replace x k v) 0 386 (set w k v).testBit := by
  intro i l
  rw [set,Nat.testBit_xor,Nat.testBit_shiftLeft,replace]
  by_cases e : i=k
  · subst i
    rw [if_pos (by omega),Nat.sub_self,decide_eq_true (by omega : k≥k),Bool.true_and]
    cases w.testBit k <;> cases v <;> decide
  rw [if_neg (by omega),p _ l]
  by_cases r : i<k
  · simp [show ¬i≥k by omega]
  have f : (w.testBit k ^^ v).toNat<2^(i-k) :=
    Nat.lt_of_lt_of_le (by cases w.testBit k <;> cases v <;> decide : (w.testBit k ^^ v).toNat<2^1)
      (Nat.pow_le_pow_right (by decide) (by omega))
  simp [Nat.testBit_lt_two_pow f]

theorem beyond (l : k<386) : drop (replace x k v) 386=drop x 386 := by
  funext i
  rw [drop,drop,replace,if_neg (by omega)]

theorem rewind (p : Future x 386 u) (h : drop x 386=Repeat.unscan u.reverse s)
    (l : u.length=128) : drop (steps x 128) 386=s := by
  rw [←l,Repeat.before,p,h,Repeat.packed]

def firstEdit (x : Tape) (v : Bool) := replace (steps x 128) 23 v
def secondEdit (x : Tape) (v z : Bool) := replace (steps (firstEdit x v) 128) 24 z

theorem gate (a b v : Bool) (s : Tape) :
    steps (seed a b s) 128 23=a ∧
    steps (firstEdit (seed a b s) v) 128 24=(!b && !v) := by
  have m:=progress (loaded a b s) 128
  have l:=progress (assigned m 23 v) 128
  exact ⟨(m 23 (by decide)).trans (early a b).2,(l 24 (by decide)).trans (mid a b v).2⟩

theorem witness (a b v z : Bool) (s : Tape) :
    served (secondEdit (seed a b s) v z) s 523 357 z := by
  have i:=loaded a b s
  have g:=Live.fits_ok i (early a b).1
  have h : drop (firstEdit (seed a b s) v) 386=
      Repeat.unscan two.reverse (install three true s) := by
    rw [firstEdit,beyond (by decide)]
    exact rewind g (Rec.tail _ _ _) lengths.1
  have j:=assigned (progress i 128) 23 v
  have t:=Live.fits_ok j (mid a b v).1
  have e : drop (secondEdit (seed a b s) v z) 386=install three true s := by
    rw [secondEdit,beyond (by decide)]
    exact rewind t h lengths.2.1
  have r:=Live.fits_ok (assigned (progress j 128) 24 z) (late a b v z)
  have m:=launch (by decide) r true (by cases z <;> decide) e
  rw [lengths.2.2] at m
  have f : (!(digit true (sign z)))=z := by cases z <;> decide
  rw [f] at m
  exact m

theorem nop (x : Tape) (k : Nat) : replace x k (x k)=x := by
  funext i
  simp [replace]
  intro e
  rw [e]

theorem drive (a b : Bool) (s : Tape) : served (seed a b s) s 523 613 (!b && !a) := by
  have p:=gate a b a s
  have m:=witness a b a (!b && !a) s
  have n : firstEdit (seed a b s) a=steps (seed a b s) 128 := by
    exact congrArg (replace (steps (seed a b s) 128) 23) p.1.symm |>.trans (nop _ _)
  have q : secondEdit (seed a b s) a (!b && !a)=steps (firstEdit (seed a b s) a) 128 := by
    exact congrArg (replace (steps (firstEdit (seed a b s) a) 128) 24) p.2.symm |>.trans (nop _ _)
  rw [q,n] at m
  unfold served at *
  rw [show 613=128+128+357 by rfl,steps_add,steps_add (seed a b s) 128 128]
  exact m

end Trail.Release

end Rule30.Grid.Revisit.Majority
