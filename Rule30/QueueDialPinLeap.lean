import Rule30.QueueDialPinGate
import Rule30.QueueDialGaugeCycle

/-! One-bit deletion takes 22 or 24 front laps in the shifted schedule. The append costs the ordinary 4 or 6 rear laps per symbol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def span (j : Nat) (v : Word) := 2^(j+3*v.length)

def price (b : Bool) := 24-2*b.toNat

theorem pop (j : Nat) (b : Bool) (v : Word) :
    focus j (b::v)+2^j*price b=focus (j+3) v := by
  rw [focus,body,focus,Nat.pow_add _ j 3,show 2^3=8 by rfl,Nat.mul_assoc,←Nat.mul_add]
  congr 1;unfold price;cases b <;> simp <;> omega

theorem shifted (j : Nat) (v : Word) : focus j v=Gong.release j v+2^j*2 := by
  rw [focus,Gong.release,←Nat.mul_add]

theorem push (j : Nat) (v a : Word) (d r : Nat) :
    Gauge.push (span j v) a d r ↔ focus j v+d=focus j (v++a) ∧ r=span j (v++a) := by
  rw [span,Gauge.extended,shifted,shifted,Nat.add_right_comm _ (2^j*2),Nat.add_right_cancel_iff]
  rfl

def lapse (h r : Nat) (b : Bool) (a : Word) (d r' : Nat) :=
  ∃u k,Gauge.laps h (price b) u ∧ Gauge.push r a k r' ∧ d=u+k

theorem sufficient (j : Nat) (v a : Word) :
    focus j v≤focus j (v++a) := by
  unfold focus
  apply Nat.mul_le_mul_left
  rw [Queue.append];omega

theorem advance (j : Nat) (b : Bool) (v a : Word) (d r : Nat) :
    lapse (2^j) (span j (b::v)) b a d r ↔
      focus j (b::v)+d=focus (j+3) (v++a) ∧ r=span (j+3) (v++a) := by
  have s : span j (b::v)=span (j+3) v := by
    rw [span,span,List.length_cons]
    congr 1;omega
  rw [lapse,s]
  constructor
  · rintro ⟨u,k,h,g,rfl⟩
    rw [←Nat.add_assoc,(Gauge.measured ..).mp h,pop]
    exact (push ..).mp g
  rintro ⟨f,rfl⟩
  have z : 2^j*price b≤d := by
    have h := sufficient (j+3) v a
    rw [←pop j b v,←f] at h
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le z
  rw [←Nat.add_assoc,pop] at f
  exact ⟨_,_,(Gauge.measured ..).mpr rfl,(push ..).mpr ⟨f,rfl⟩,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
