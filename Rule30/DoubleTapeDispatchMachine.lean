import Rule30.DoubleTapeDispatchGuard

/-! A computable finite patch on fixed tails. The first temporal
answer at the origin reports the same final borrow that selects
the indefinitely recurring pair of physical arithmetic registers. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Code
open Ruler
open Rule30.Two.Feedback
set_option Elab.async false

variable (c : Code)

def periods := (18*c.duration+1115)/508
def delay := 508*c.periods
def displacement := Dispatch.origin c.line c.duration c.delay
def row (s : Five.State) := send (c.align s) c.line c.duration c.delay
def lastSite : Int := 8-c.displacement

theorem enough : span c.duration c.delay := by
  unfold span delay periods
  omega

theorem patch (s : Five.State) :
    (∀ i<0, c.row s i=Dispatch.left i) ∧ (∀ i≥c.lastSite, c.row s i=false) := by
  refine ⟨(c.prepared s).fixed (d:=c.periods) c.enough,?_⟩
  intro i hi
  unfold lastSite displacement at hi
  rw [row,send,shift,align,Five.FromRay.high _ _ _ _ _ (by omega)]

theorem physical (s : Five.State) (t : Nat) (i : Int) :
    run (c.row s) (c.extra+t) (i+c.extra-c.displacement)=run (c.initial s) t i := by
  rw [readLater,row,send,move,c.aligned,readFrame,readFrame,move,shift]
  apply congrArg (frame (c.initial s) t)
  unfold displacement
  omega

theorem answer (s : Five.State) :
    First (c.row s) 0 (8*c.delay-9) (c.result s) ∧
    (∀ t≤8*c.delay, run (c.row s) t 0=run (Dispatch.reference c.delay) t 0) :=
  ⟨(c.prepared s).first c.enough,(c.prepared s).identical c.enough⟩

theorem accepts (s : Five.State) :
    accepted (c.row s) ↔ c.input s=true ∧ c.amount=0 := by
  rw [(c.answer s).1.accepts,result,Bool.and_eq_true,decide_eq_true_eq]

theorem dispatch (s : Five.State) :
    let x := frame (c.row s) (8*c.duration)
    let j := output c.duration c.delay
    x j=c.result s ∧ Running x j (c.result s) := by
  have h := (c.prepared s).moved c.delay
  exact ⟨h.2.1,Launch.running h⟩

/-- At an accepting endpoint, every pair of consecutive openings
after warmup admits the cross-register intervention at one of them. -/
theorem feedback (s : Five.State) (h : accepted (c.row s)) (k : Nat) (lo : 608≤k) :
    let x := frame (c.row s) (8*c.duration)
    let j := output c.duration c.delay
    Crossed (opening x k) (edge j k) ∨ Crossed (opening x (k+1)) (edge j (k+1)) := by
  have g := (c.dispatch s).2
  rw [(c.answer s).1.accepts.mp h] at g
  obtain ⟨p,a,_⟩ := g k lo
  have u := a.recur 0
  dsimp only
  rw [show opening (frame (c.row s) (8*c.duration)) (k+1)=
      frame (opening (frame (c.row s) (8*c.duration)) k) 8 by
        unfold opening;rw [show 8*(k+1)+7=8*k+7+8 by omega,Ruler.add _ (8*k+7) 8],
    show edge (output c.duration c.delay) (k+1)=edge (edge (output c.duration c.delay) k) 1 by
      unfold edge;omega]
  rw [Nat.mul_zero,Ruler.origin,show edge (edge (output c.duration c.delay) k) 0=
    edge (output c.duration c.delay) k by unfold edge;omega] at u
  exact u

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Code
