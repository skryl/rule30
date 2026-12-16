import Rule30.CyclicScanTripMachine

/-! The upper bit of the first station can be a generated scan result.
The independent lower bit, control program and sender are fixed before the
scan begins. Veto and date are the actual two cells of the last station. -/
namespace Rule30.CyclicScan.Trip
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update)
open Routing.Op (LeftEq)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def point (r m k : Nat) := origin r (Gate.stage m) k+10
def westward (r m k : Nat) (p : Twin.Code) (v : Bool) :=
  mount r (Gate.stage m) k p (false,v) (fun _ => false)
def fromScan (r k : Nat) (p : Twin.Code) (v : Bool) (w : Input) :=
  CyclicScan.Canal.load w (point r w.length k) (westward r w.length k p v)

theorem replaceA {r q k : Nat} {p : Twin.Code} {a b : Bool} {x y : Row}
    (h : Live y r q k p (false,b))
    (c : ∀i<origin r q k+10-1,x i=y i) (l : x (origin r q k+10-1)=false)
    (d : x (origin r q k+10)=a) : Live x r q k p (a,b) := by
  refine ⟨?_,?_⟩
  · intro i u
    rw [view,c _ (by omega)]
    exact h.1 _ u
  intro i u
  rw [view,Int.zero_add]
  by_cases t : i<9
  · have g := h.2 i u
    rw [view,Int.zero_add] at g
    rw [c _ (by omega),←g]
    exact (show ∀a b : Bool,∀i : Fin 9,(Trio.stored a b true).testBit i.val=
      (Trio.stored false b true).testBit i.val by decide) a b ⟨i,t⟩
  rcases show i=9 ∨ i=10 by omega with rfl|rfl
  · rw [show origin r q k+↑(9:Nat)=origin r q k+10-1 by omega,l]
    cases a <;> cases b <;> decide
  rw [show origin r q k+↑(10:Nat)=origin r q k+10 by omega,d]
  cases a <;> cases b <;> decide

variable (r k : Nat) (p : Twin.Code) (v : Bool) (w : Input)

theorem handoff :
    let q := Gate.stage w.length
    Live (run (fromScan r k p v w) q) r q k p (Gate.survives w,v) := by
  obtain ⟨h,l,d⟩ := CyclicScan.Canal.handoff w (point r w.length k) (westward r w.length k p v)
  exact replaceA (ready _ _ _ _ (false,v) (fun _ => false)) h l d

theorem scan (i : Nat) :
    let q := Gate.stage w.length
    let z := Twin.eval p 0 (Gate.survives w,v) k
    Meter.Thirteen.FirstAt (Meter.Thirteen.alarm (run (fromScan r k p v w))) i ↔
      z.1=false ∧ i=date r q k z.2 :=
  first (handoff r k p v w) i

theorem start : Lower (fromScan r k p v w) 0 11 := by
  have g := (active (handoff r k p v w)).prior 0 (by unfold elapsed;omega)
  exact g.west.phase (by omega)

end Rule30.CyclicScan.Trip
