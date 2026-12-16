import Rule30.TrackChimeCycleRead

/-! Positions remain strictly ordered despite testing different raw
polarity offsets. All commands lie on the same 2^21 grid. -/
namespace Rule30.TrackChime.Cycle.Board
open HiddenTile.Ivy.Fifo (Word)
open TrackUniform (gate stepSize turn)
open DoubleRelay.Bobbin.Track hiding frame
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {P w : Word} {H : Prop} {i j : Nat} (a : Board P w)

def base (P w : Word) (i : Nat) := (gate P w).P * (TrackTriplet.first w+TrackTriplet.moment P w i)

theorem interval (g : Latch.Emitter P w H) (i : Nat) :
    base P w i+140*stepSize P w i ≤ a.tick i ∧
    a.tick i ≤ base P w i+210*stepSize P w i := by
  rw [a.date g,Nat.mul_add,base,stepSize,pause,Nat.pow_succ,
    ←Nat.mul_assoc (gate P w).P,←Nat.mul_assoc (gate P w).P]
  unfold count
  split <;> omega

theorem locate (g : Latch.Emitter P w H) (i : Nat) :
    base P w i+137*stepSize P w i ≤ a.pin i ∧
    a.pin i ≤ (base P w i:Int)+211*stepSize P w i := by
  have l : 2*a.R≤stepSize P w i :=
    Nat.le_trans a.short (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have e := a.lower (3*i+1)
  rw [Nat.pow_succ,←Nat.mul_assoc,show (gate P w).P*2^(3*i)=stepSize P w i from rfl] at e
  have v := a.width
  have u := a.upper (3*i+1)
  have f := a.interval g i
  unfold pin
  omega

theorem positive (g : Latch.Emitter P w H) (i : Nat) : 0<a.pin i := by
  have v := (a.locate g i).1
  have l : 2*a.R≤stepSize P w i :=
    Nat.le_trans a.short (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have := a.pulse.positive
  omega

theorem ordered (g : Latch.Emitter P w H) (h : i<j) :
    a.tick i<a.tick j ∧ a.pin i<a.pin j := by
  have b : base P w i≤base P w j := Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.le_of_lt (TrackTriplet.increasing P w h)) _)
  have f : 8*stepSize P w i≤stepSize P w j := by
    rw [stepSize,stepSize,Nat.mul_left_comm 8]
    apply Nat.mul_le_mul_left
    rw [show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have l : 0<stepSize P w i := Nat.mul_pos ((gate P w).e.positive _) (Nat.two_pow_pos _)
  have i₁ := (a.interval g i).2
  have j₁ := (a.interval g j).1
  have i₂ := (a.locate g i).2
  have j₂ := (a.locate g j).1
  omega

/-- Proposed travel time only. No physical dispatcher is assumed. -/
def delivery (lag i : Nat) := a.tick i+turn*((a.pin i).toNat+lag)
def received (lag t : Nat) := ∃i,a.bit i=true ∧ a.delivery lag i=t

theorem increasing (g : Latch.Emitter P w H) (lag : Nat) (h : i<j) :
    a.delivery lag i<a.delivery lag j := by
  have := a.ordered g h
  unfold delivery turn
  omega

theorem grid (g : Latch.Emitter P w H) (lag i : Nat) :
    ∃n,Trio.date 0 n=a.delivery lag i := by
  have e : 2097152 ∣ a.tick i := by
    rw [a.date g]
    exact Nat.dvd_mul_right_of_dvd (TrackUniform.lattice P w) _
  refine ⟨a.delivery lag i/2097152,?_⟩
  unfold Trio.date delivery turn
  omega

theorem aligned (g : Latch.Emitter P w H) (lag i : Nat) :
    a.delivery lag i%35=TrackTriplet.arrival P w (adjust w) i%35 := by
  have e : (gate P w).P*(TrackTriplet.first w+TrackTriplet.moment P w i+pause a.device (3*i))%35 =
     11*(TrackTriplet.first w+TrackTriplet.moment P w i+pause a.device (3*i))%35 := by
    rw [Nat.mul_mod,TrackUniform.residue,←show 11%35=11 from rfl,←Nat.mul_mod]
  have z : adjust w=11*TrackTriplet.first w%35 := rfl
  have r := phase a.device (3*i)
  have s := TrackTriplet.scaled P (TrackTriplet.moment P w i)
  rw [delivery,a.date g,TrackTriplet.arrival,TrackTriplet.physical,z]
  unfold turn
  omega

end Rule30.TrackChime.Cycle.Board
