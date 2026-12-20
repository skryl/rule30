import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderRun

/-!
The sum itself participates in the next operation. Substituting
one ordinary cell two ticks before the carry is available alters
every subsequent carry through a run of unequal operand pairs.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
open Carrier (ray)
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

variable {x : Row} {t : Nat} {p : Digit} {c : Bool} {w : Word}

theorem logic : ∀p c,update p (plus p c)=carry p c ∧
    (update p (!(plus p c))≠carry p c ↔ p.1≠p.2) := by
  rintro ⟨a,b⟩
  revert a b
  decide +kernel

theorem Machine.edit (h : Machine x t c (p::w)) (v : Bool) :
    Machine (alter x (t+4) 4 v) 2 (update p v) w := by
  have g := (h.midpoint.replace v).run
  rw [show tail.length=2 by rfl,←Carrier.add,Nat.zero_add,(table p c).2.2.1 v] at g
  exact g

theorem Machine.cause (h : Machine x t c (p::w)) (v : Bool) :
    let d := t+4
    let i : Int := 4-↑d
    let y := Guard.trial x d i v
    Rule30.run x d i=plus p c ∧ y i=v ∧ (∀j,j≠i → y j=Rule30.run x d j) ∧
    Rule30.run y 2 (i-2)=update p v ∧
    read (alter x d 4 v) 2 w.length=first w+second w+(update p v).toNat := by
  have a := h.edit v
  have g := a.here
  rw [result,location,show (4:Int)-↑(t+4+2:Nat)=4-↑(t+4:Nat)-2 by omega] at g
  exact ⟨h.sum,if_pos rfl,fun _ l=>if_neg l,g,a.add⟩

theorem Machine.effect (h : Machine x t c (p::w)) :
    let d := t+4
    let i : Int := 4-↑d
    let y := Guard.trial x d i (!(Rule30.run x d i))
    Rule30.run y 2 (i-2)≠Rule30.run x (t+6) (i-2) ↔ p.1≠p.2 := by
  dsimp only
  have z := h.cause (!(plus p c))
  have a := h.next.here
  rw [result,ray,show (4:Int)-↑(t+6:Nat)=4-↑(t+4:Nat)-2 by omega] at a
  rw [z.1,z.2.2.2.1,a]
  exact (logic p c).2

def Passes (w : Word) := ∀p∈w,p.1≠p.2

theorem passthrough (h : Passes w) (b : Bool) : final b w=b := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have d := h p (by simp)
    have e : carry p b=b := by
      obtain ⟨a,k⟩ := p
      cases a <;> cases k <;> cases b <;> first | rfl | exact absurd rfl d
    rw [final,e]
    exact ih fun q z=>h q (by simp [z])

theorem Machine.ripple (h : Machine x t c (p::w)) (r : Passes w) (v : Bool) :
    let d := t+4
    let i : Int := 4-↑d
    let y := Guard.trial x d i v
    Rule30.run y (2+6*w.length) (i-↑(2+6*w.length:Nat))=update p v := by
  have z := (h.edit v).out
  rw [result,location,passthrough r,show (4:Int)-↑(t+4+(2+6*w.length):Nat)=
    4-↑(t+4:Nat)-↑(2+6*w.length:Nat) by omega] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
