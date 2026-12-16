import Rule30.ForwardLoomRecallCase

/-! A physical store comparison ending in another live Seam writer.
Each pair chooses a bit followed by a high. When the bit is low
the additional boundary bit must agree with the actual site 1. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched Watched.Control

abbrev Plan := List Pair

def control : Plan → Rail → Rail
  | [],p => p
  | (c,d)::w,p => Probe.prepare (shove (control w p) true) c d

def fits : Plan → Nat → Bool
  | [],_ => true
  | (c,d)::w,x => (c || x.testBit 0 == d) && fits w (tick true (tick c x))

def sweep : Plan → Nat → Nat
  | [],x => x
  | (c,_)::w,x => sweep w (tick true (tick c x))

def visit (w : Plan) (p : Rail) (x : Nat) := build (control w p) x

theorem advance (c d : Bool) (w : Plan) (p : Rail) (x : Nat)
    (g : fits ((c,d)::w) x=true) :
    run (visit ((c,d)::w) p x) 1=build (shove (control w p) true) (tick c x) := by
  rw [fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at g
  rcases g.1 with e|e
  · subst c
    suffices h : Probe.prepare (shove (control w p) true) true d=
        shove (shove (control w p) true) true by
      rw [visit,control,h]
      exact Watched.Control.one _ _ _ (by simp)
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      have u (j : Nat) (r : Rail) : pairs r (true,d) (j+1)=pairs r (true,false) (j+1) := by
        induction j with
        | zero => rfl
        | succ j ih => exact congrArg (push (r (j+1))) ih
      exact congrArg Prod.fst (u _ _)
  subst d
  exact Probe.advance _ _ _

theorem pair (c d : Bool) (w : Plan) (p : Rail) (x : Nat)
    (g : fits ((c,d)::w) x=true) :
    run (visit ((c,d)::w) p x) 2=visit w p (tick true (tick c x)) := by
  rw [show (2:Nat)=1+1 by decide,run_add,advance _ _ _ _ _ g]
  exact Watched.Control.one _ _ _ (by simp)

end Rule30.ForwardLoom.Rejoin
