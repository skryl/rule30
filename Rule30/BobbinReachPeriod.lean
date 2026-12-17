import Rule30.BobbinPinResult
import Rule30.WatchHeadCanalWitness

/-! A stationary locked Canal wall witnesses every dyadic moving-frame change within six cells. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reach
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {x y : Row} {c : Clock} {u w : Word} {b d : Int} {i j k m n p r s t : Nat}

theorem small (t : Nat) : extra t≤6 := by
  unfold extra
  split <;> decide

theorem slips (h : Lower x d 0) (q : Lower (run x (2^r)) d (2^r)) :
    ∃ i,d-↑(2^r:Nat)-6≤i ∧ frame x (2^r) i≠x i := by
  let t := 2^r
  let v := extra (t%533)
  have b := small (t%533)
  refine ⟨d-↑t-↑v,?_,?_⟩
  · unfold v t at *;omega
  change run x t (d-↑t-↑v+↑t)≠x (d-↑t-↑v)
  rw [show d-↑t-↑v+↑t=d-↑v by omega,q,show d-↑t-↑v=d-↑(t+v:Nat) by omega,h]
  rw [←period 0,show (t+v)%533=(t%533+v)%533 by omega,period 0]
  exact distinct r

theorem barrier (h : Locked x d p) :
    ∃ i,d-↑(2^r:Nat)-19≤i ∧ frame x (2^r) i≠x i := by
  let v := 13-p%13
  have f (j : Nat) : Locked (run x j) d (p+j) := by
    induction j with
    | zero => exact h
    | succ j ih => exact ih.step.2
  have z : Lower (run x v) d 0 := (f v).1.phase (by unfold v;omega)
  have u : Lower (run (run x v) (2^r)) d (2^r) := by
    rw [←run_add]
    exact (f _).1.phase (by unfold v;omega)
  obtain ⟨j,l,g⟩ := slips z u
  apply Classical.byContradiction
  intro e
  have a : ∀ i≥d-↑(2^r:Nat)-19,frame x (2^r) i=x i := by
    intro i y
    exact Classical.byContradiction (fun q => e ⟨i,y,q⟩)
  have b := Ruler.same a v (j-↑v) (by unfold v at *;omega)
  rw [←Ruler.add,frame,frame,Int.sub_add_cancel,
    show j-↑v+↑(2^r+v:Nat)=j+↑(2^r:Nat) by omega,Nat.add_comm,run_add] at b
  exact g b

end Rule30.ForwardLoom.Bobbin.Fifo.Reach
