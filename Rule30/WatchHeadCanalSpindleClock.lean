import Rule30.WatchHeadCanalSpindle

/-! Unit stride, header 10 at sites 40 and 41. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
open Fast (Clock)
open Watched.Control.Motion.Vault (Ray.walk)

variable (s : Case)

private theorem fixed : Ray.walk (fuel s) 1 >>>39=fuel s >>>39 := by
  cases s with
  | empty => decide +kernel
  | one a => cases a <;> decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel
  | triple a b c => cases a <;> cases b <;> cases c <;> decide +kernel

def sender : Clock where
  x := start s
  d := 40
  P := 1
  E := Binary.age 0 (tape s)
  B := fun j => witness 0 40 (2^j)
  H := (field s).returns (k:=39) (fixed s)
  L := by
    intro j
    rw [Nat.one_mul]
    exact (base s).changed 40 j

theorem loaded : Binary.Loaded (sender s) program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (fuel s).testBit (39+i.val))=Fast.raw program := by
    cases s with
    | empty => decide +kernel
    | one a => cases a <;> decide +kernel
    | pair a b => cases a <;> cases b <;> decide +kernel
    | triple a b c => cases a <;> cases b <;> cases c <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←field s]
  change start s (40+↑i.val)=_
  congr 1;omega

theorem atTap (j r : Nat) (h : Ray.walk (fuel s>>>r) (1*2^j)=(fuel s>>>r) ^^^ 1) :
    (sender s).tap j=1+↑r := (sender s).locate ((field s).higher r) j h

theorem addresses :
    (sender s).tap 1=34 ∧ (sender s).tap 2=33 ∧
    (sender s).tap 3=31 ∧ (sender s).tap 4=30 := by
  refine ⟨atTap s 1 33 ?_,atTap s 2 32 ?_,atTap s 3 30 ?_,atTap s 4 29 ?_⟩
  all_goals
    cases s with
    | empty => decide +kernel
    | one a => cases a <;> decide +kernel
    | pair a b => cases a <;> cases b <;> decide +kernel
    | triple a b c => cases a <;> cases b <;> cases c <;> decide +kernel

theorem tapBit (j t : Nat) :
    (sender s).row t (1+↑j)=(Ray.walk (fuel s) t).testBit j :=
by
  rw [Clock.row,show (sender s).P=1 from rfl,Nat.one_mul]
  exact (field s).run t j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
