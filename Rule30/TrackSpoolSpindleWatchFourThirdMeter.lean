import Rule30.TrackSpoolSpindleWatchFourThirdEdit

/-!
The extra two output rays feed a second physical plate. Its result
is the sum of the incoming value and the fresh bit, saturated at
two. The full 14-cell result distinguishes the first transition
to two from an already saturated input.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Third
open Ruler (frame)
open HiddenTile (Strip)
open StripPlan (Part)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 25000
set_option maxHeartbeats 15000000
set_option Elab.async false

def meter : Part := ⟨23,15,0x5db44b,by decide,by decide⟩
def add (q : State) (c : Bool) : State := ⟨min 2 (q.val+c.toNat),by omega⟩
def mark (q : State) (c : Bool) : Nat :=
  match q with
  | 0 => if c then 0x1300 else 0x2600
  | 1 => if c then 0x2b00 else 0x1300
  | 2 => 0x3b00
  | _ => 0xb00
def Total (z : Row) (j : Int) (q : State) (c : Bool) := Strip z j 14 (mark q c)
def crossing (z : Row) (j : Int) := z (j+11) && !z (j+12) && z (j+13)

theorem values : ∀q : State,∀c : Bool,
    mark q c%4096=word (add q c) ∧
    (((mark q c).testBit 11 && !(mark q c).testBit 12 && (mark q c).testBit 13)=true ↔
      q=1 ∧ c=true) := by
  decide +kernel

theorem table : ∀q : State,∀c : Bool,∀u : Fin 128,
    advance (2^23*(16384*u.val+record q c)+meter.code) 15%16384=mark q c := by
  decide +kernel

variable {z : Row} {j : Int} {c : Bool} {q : State} {ps : List Part}

theorem Total.port (h : Total z j q c) : Port z j (add q c) :=
  h.trim (by decide) (values q c).1

theorem Total.test (h : Total z j q c) : crossing z j=true ↔ q=1 ∧ c=true := by
  have a : z (j+11)=(mark q c).testBit 11 := h 11 (by decide)
  have b : z (j+12)=(mark q c).testBit 12 := h 12 (by decide)
  have f : z (j+13)=(mark q c).testBit 13 := h 13 (by decide)
  rw [crossing,a,b,f,(values q c).2]

theorem read (h : Triple z j q c) (s : StripPlan.Ready z j (meter::ps)) :
    Total (frame z 15) (j-23) q c ∧ StripPlan.Ready (frame z 15) (j-23) ps := by
  obtain ⟨u,v⟩ := Burst.room h (facts.1 q c).1 7
  have b := HiddenTile.Pace.join s.first v meter.bound
  refine ⟨(steps b 15).trim (Nat.le_refl _) (table q c u),s.again ?_⟩
  intro i l
  change i+23<30 at l
  exact h.port.clear i (by omega)

theorem controlled (h : Port z j q) (s : StripPlan.Ready z j (plate c::meter::ps))
    (d : Bool) :
    z (j-5)=c ∧ revised z j d (j-5)=d ∧ (∀i,i≠j-5 → revised z j d i=z i) ∧
    Triple (frame (revised z j d) 18) (j-29) q d ∧
    Total (frame (revised z j d) 33) (j-52) q d ∧
    StripPlan.Ready (frame (revised z j d) 33) (j-52) ps := by
  obtain ⟨a,b,f,t,r⟩ := edit h s d
  refine ⟨a,b,f,t,?_⟩
  rw [show (33:Nat)=18+15 by decide,Ruler.add,show j-52=j-29-23 by omega]
  exact read t r

end Rule30.TrackSpool.Spindle.Watch.Four.Third
