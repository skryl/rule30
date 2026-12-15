import Rule30.DoubleTapeDispatchCount

/-! Every fourth overflow probe reports the original answer.
Starting with a change at any one circulating carry, all later
probes in that same class report its complement. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
set_option Elab.async false

def changedFlag (x : Row) (t i n : Nat) :=
  let k := i+1+n
  !run (changed alternating x t i) (t+time alternating k-instant alternating t i+5391)
    (1+position alternating k-5103)

theorem changedFlag.physical (x : Row) (t i n : Nat) :
    overflow (other alternating x t i n)=changedFlag x t i n := by
  let k := i+1+n
  let a := t+time alternating k-instant alternating t i
  change overflow (shift (run (changed alternating x t i) a) (1+position alternating k))=
    (!run (changed alternating x t i) (a+5391) (1+position alternating k-5103))
  rw [overflow,second,←Ruler.add,issue.time,moved,move,shift,frame,←run_add,←run_add,
    show a+5376+(7+8)=a+5391 by omega,
    show (-16:Int)+274+(1+position alternating k+↑(5376:Nat)-↑(10752:Nat))+↑(7+8:Nat)=
      1+position alternating k-5103 by omega]

variable {x : Row} {t : Nat}

theorem Started.flipOverflow (h : Started alternating x t) (i n : Nat)
    (on : clock (i+1+n)=true) : changedFlag x t i n=(!flag x t (i+1+n)) := by
  obtain ⟨a,b,r,_⟩ := h.persistent i n
  rw [←changedFlag.physical,←flag.physical,station,a.written.2.2.2,b.written.2.2.2,r]
  rw [show (alternating (i+1+n)).1=true from on,Bool.and_true,Bool.and_true]

theorem Started.reversed (h : Started alternating x t) (i n : Nat) (after : i<4*n+1) :
    changedFlag x t i (4*n-i)=(!focus x t 0) := by
  have e : i+1+(4*n-i)=4*n+1 := by omega
  rw [h.flipOverflow,e,h.signal]
  rw [e,clock,decide_eq_true (by omega)]

def Counting (x : Row) (P : Prop) :=
  Pulse.eventuallyRepeats x ∧ (∃ a : Int, ∀ i≥a, x i=false) ∧ (accepted x ↔ P) ∧
  ∃ t q, First x 0 t q ∧ (q=true ↔ P) ∧
    Started alternating x (t+9) ∧ focus x (t+9) 0=q ∧
    (∀ i, count (station x (t+9) i)=(2*q.toNat+i)%4) ∧
    (∀ n, flag x (t+9) (4*n+1)=true ↔ P) ∧
    ∀ i n, i<4*n+1 → (changedFlag x (t+9) i (4*n-i)=true ↔ ¬P)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop

namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Code
open Loop
open Two.Feedback
set_option Elab.async false

variable (c : Code) (s : Five.State)

def graft (program : Script) := Loop.attach program (c.row s) (8*c.delay)

theorem preserve (program : Script) (t : Nat) (i : Int) (hi : 1-↑(8*c.delay:Nat)+t≤i) :
    run (c.graft s program) t i=run (c.row s) t i :=
  attach.high _ _ _ _ _ hi

theorem launch (program : Script) :
    First (c.graft s program) 0 (8*c.delay-9) (c.result s) ∧
    Started program (c.graft s program) (8*c.delay) ∧
    focus (c.graft s program) (8*c.delay) 0=c.result s := by
  obtain ⟨p,h⟩ := c.dock s
  obtain ⟨g,u,_⟩ := attach.hit program h
  have a := c.enough
  unfold Dispatch.span at a
  have e : 8*c.delay-9+9=8*c.delay := by omega
  have f := attach.first program (c.answer s).1 (e.symm ▸ h :
    Dock (run (c.row s) (8*c.delay-9+9)) 1 (c.result s) p)
  rw [e] at f
  exact ⟨f,g,u⟩

theorem count {P : Prop} (a : accepted (c.row s) ↔ P) : Counting (c.graft s alternating) P := by
  have e := c.enough
  unfold Dispatch.span at e
  obtain ⟨f,h,q⟩ := c.launch s alternating
  have val := (c.answer s).1.accepts.symm.trans a
  refine ⟨attach.periodic _ _ _ 0 2 (by decide) (fun i _ => alternating.periodic i),
    ⟨max 0 c.lastSite,?_⟩,f.accepts.trans val,_,_,f,val,?_⟩
  · intro i hi
    have eq := c.preserve s alternating 0 i (by omega)
    exact eq.trans ((c.patch s).2 i (by omega))
  rw [show 8*c.delay-9+9=8*c.delay by omega]
  refine ⟨h,q,?_,?_,?_⟩
  · intro i
    rw [h.count,q]
  · intro n
    rw [h.signal,q]
    exact val
  intro i n hi
  rw [h.reversed i n hi,q,←val]
  cases c.result s <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Code
