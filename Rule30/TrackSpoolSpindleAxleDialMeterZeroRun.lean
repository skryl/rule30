import Rule30.TrackSpoolSpindleAxleDialMeterZeroBack

/-!
Exact zero test. No late pulse can be accepted in the fixed test
window. Pulses delayed by at least two periods are still present as
ordinary payload-carrying inputs at the original seam afterwards.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Zero
open Ruler (frame)
open Packet (Has trit)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

def Pending (x : Row) (j : Int) (t : Nat) (b : Bool) :=
  (∀k,12*k≤t → Border (frame x (12*k)) j) ∧
    Has (frame x t) j 16 (trit.state (Ruler.pulse (!b)))
def Take (x y : Row) (j : Int) (b : Bool) :=
  Below x y (j-50) ∧ Seen x j b
def bit (c : Nat) (b : Bool) := decide (c=0) && b

variable {x y z : Row} {j : Int} {T c t : Nat} {b : Bool}

theorem pending (h : Input x j t b) : Pending x j t b := by
  refine ⟨?_,h.2.2⟩
  intro k l i e
  rw [h.1.keep _ l _ (by omega)]
  exact h.2.1 i e

theorem Pending.east (h : Pending x j t b) (u : ∀i,j-24≤i → z i=x i) :
    Pending z j t b := by
  constructor
  · intro k l i r
    rw [Ruler.same u _ _ (by omega)]
    exact h.1 _ l _ r
  intro i l
  rw [Ruler.same u _ _ (by omega)]
  exact h.2 _ l

theorem Pending.wait (h : Pending x j (T+t) b) (e : 12∣T) :
    Pending (frame x T) j t b := by
  obtain ⟨n,rfl⟩ := e
  refine ⟨?_,by rw [←Ruler.add];exact h.2⟩
  intro k l
  rw [←Ruler.add,←Nat.mul_add]
  exact h.1 _ (by omega)

theorem issue (h : Pending x j (T+12*c) b) (e : 12∣T)
    (u : Below x (prepare y j T) (j-24)) :
    Take (frame x (T+24)) y j (bit c b) := by
  have a := frozen (fun k l=>h.1 _ (by omega)) u
  have s := h.wait e
  have d := s.1 0 (by omega)
  rw [Nat.mul_zero,Ruler.origin] at d
  obtain ⟨v,p⟩ := release a d
  rw [Ruler.add]
  refine ⟨p,?_⟩
  by_cases z : c=0
  · subst c
    have g := s.2
    rw [Nat.mul_zero,Ruler.origin] at g
    exact early v g
  rw [bit,decide_eq_false z,Bool.false_and]
  exact late v (s.1 1 (by omega))

theorem signal (h : Pending x j (T+12*c) b) (e : 12∣T) (y : Row) :
    let v := frame (board x y j T) (T+24)
    Take v y j (bit c b) ∧ v (j-42)=bit c b ∧
      (2≤c → Pending v j (12*(c-2)) b) := by
  have a := h.east (z:=board x y j T) (fun i l=>if_neg (by omega))
  have v := issue a e (y:=y) (fun _ l=>if_pos l)
  refine ⟨v,pin v.2,?_⟩
  intro l
  rw [show T+12*c=T+24+12*(c-2) by omega] at a
  exact a.wait (by omega)

theorem convert (h : Input x j (T+12*c) b) (e : 12∣T) (y : Row) :
    Take (frame (board x y j T) (T+24)) y j (bit c b) :=
  (signal (pending h) e y).1

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Zero
