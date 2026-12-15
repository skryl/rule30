import Rule30.WatchHeadCanalNeedle

/-! A unit of binary Queue age costs two ordinary ticks. The
physical header is 01 at sites 50 and 51. Both input taps are
literal switches at sites 44 and 42. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
open Fast (Clock)
open Watched.Control.Motion.Vault (Ray.walk)

variable (s : Case)

private theorem fixed : Ray.walk (fuel s) 2 >>>49=fuel s >>>49 := by
  cases s with
  | empty | zero | one => decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel

def sender : Clock where
  x := start s
  d := 50
  P := 2
  E := Binary.age 0 (tape s)
  B := fun j => witness 0 50 (2^(1+j))
  H := (field s).returns (k:=49) (fixed s)
  L := by
    intro j
    have p := (base s).changed 50 (1+j)
    rw [Nat.pow_add] at p ⊢
    exact p

theorem loaded : Binary.Loaded (sender s) program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (fuel s).testBit (49+i.val))=Fast.raw program := by
    cases s with
    | empty | zero | one => decide +kernel
    | pair a b => cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←field s]
  change start s (50+↑i.val)=_
  congr 1;omega

theorem atTap (j r : Nat) (h : Ray.walk (fuel s>>>r) (2*2^j)=(fuel s>>>r) ^^^ 1) :
    (sender s).tap j=1+↑r := (sender s).locate ((field s).higher r) j h

theorem addresses :
    (sender s).tap 1=44 ∧ (sender s).tap 2=42 ∧ (sender s).tap 3=41 := by
  refine ⟨atTap s 1 43 ?_,atTap s 2 41 ?_,atTap s 3 40 ?_⟩
  all_goals
    cases s with
    | empty | zero | one => decide +kernel
    | pair a b => cases a <;> cases b <;> decide +kernel

theorem child : (sender (.pair true false)).tap 4=37 :=
  atTap _ 4 36 (by decide +kernel)

theorem tapBit (j t : Nat) :
    (sender s).row t (1+↑j)=(Ray.walk (fuel s) (2*t)).testBit j :=
  (field s).run (2*t) j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
