import Rule30.LampStopBorrowToggleContactOctetFieldControl

/-!
The six raw control sites always return. The value at ray zero
is independently writable, and a positive control complements it
once every sixteen visits at all phases.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7800

variable {x y : Row} {a b c d : Bool} {k : Nat}

theorem Ready.cyclic (h : Ready x) : Change x (frame x cycle) (select x) := by
  let f := fun i : Nat => x (0+↑i)
  let z := Plan.Packed.pack f 9
  have raw : Has x 0 9 z := by
    intro i l
    rw [show z=Plan.Packed.pack f 9 by rfl,Plan.Packed.pack_bit,decide_eq_true l]
    rfl
  have e := launch h raw (Plan.Packed.pack_lt f 9)
  have osc : ∀i,9≤i → frame x cycle i=x i := h.returned 16
  have g : ∀i,9≤i → frame (frame x 157) cycle i=frame x 157 i := by
    intro i l
    rw [←Ruler.add,Nat.add_comm,Ruler.add,Ruler.same osc _ _ l]
  have c := toggled h.clock _ _ _ e.1 g
  rw [e.2,←Ruler.add,Nat.add_comm,Ruler.add] at c
  exact c.earlier osc

theorem Ready.loop (h : Ready x) (t : Nat) :
    Change (frame x t) (frame x (t+cycle)) (select x) := by
  rw [Nat.add_comm,Ruler.add]
  exact h.cyclic.later t

theorem Ready.repeat (h : Ready x) (k : Nat) :
    Change x (frame x (cycle*k)) (select x && decide (k%2=1)) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin]
    exact ⟨by simp,fun _ _=>rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    have a := h.loop (cycle*k)
    refine ⟨?_,fun i l=>(a.2 _ l).trans (ih.2 _ l)⟩
    rw [a.1,ih.1,show decide ((k+1)%2=1)= !decide (k%2=1) by
        by_cases m : k%2=1
        · rw [decide_eq_true m,decide_eq_false (show ¬(k+1)%2=1 by omega)];rfl
        rw [decide_eq_false m,decide_eq_true (show (k+1)%2=1 by omega)];rfl]
    exact (by decide : ∀v w t : Bool,(v ^^ (w && t) ^^ w)=(v ^^ (w && !t))) _ _ _

theorem Ready.nor (h : Ready x) (p : x 3=false) (k : Nat) :
    Change x (frame x (cycle*k))
      (!(x 4 || x 6 || x 7 || x 8) && decide (k%2=1)) := by
  have e : select x= !(x 4 || x 6 || x 7 || x 8) := by
    rw [select,p]
    cases x 4 <;> cases x 6 <;> cases x 7 <;> cases x 8 <;> rfl
  rw [←e]
  exact h.repeat k

structure Armed (x : Row) (a b : Bool) : Prop where
  ready : Ready x
  pins : x 6=true ∧ x 7=true ∧ x 8=false
  control : x 3=a
  data : x 0=b

theorem Armed.uses (h : Armed x a b) : select x=a := by
  obtain ⟨u,v,w⟩ := h.pins
  rw [select,u,v,w,h.control]
  rfl

theorem Armed.next (h : Armed x a b) (k : Nat) :
    Armed (frame x (cycle*k)) a (b ^^ (a && decide (k%2=1))) := by
  have e := h.ready.repeat k
  rw [h.uses] at e
  refine ⟨fun i l=>(e.2 _ (by omega)).trans (h.ready i l),?_,
    (e.2 3 (by decide)).trans h.control, e.1.trans (by rw [h.data])⟩
  rw [e.2 6 (by decide),e.2 7 (by decide),e.2 8 (by decide)]
  exact h.pins

def arm (x : Row) (a : Bool) := HiddenTile.Relay.put x 3 a

theorem Armed.arm (h : Armed x a b) (c : Bool) : Armed (Control.arm x c) c b := by
  have e (i) (l : i≠3) : Control.arm x c i=x i := if_neg l
  refine ⟨fun i l=>(e i (by omega)).trans (h.ready i l),?_,by rfl,?_⟩
  · rw [e 6 (by decide),e 7 (by decide),e 8 (by decide)]
    exact h.pins
  exact h.data

theorem Armed.steer (h : Armed x a b) (i : Nat) (c : Bool) (k : Nat) :
    let z := frame x (cycle*i)
    let y := Control.arm z c
    z 3=a ∧ y 3=c ∧ (∀r,r≠3 → y r=z r) ∧
      Armed (frame y (cycle*k)) c (z 0 ^^ (c && decide (k%2=1))) := by
  have p := h.next i
  refine ⟨p.control,rfl,fun _ l=>if_neg l,?_⟩
  dsimp only
  rw [p.data]
  exact (p.arm c).next k

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control
