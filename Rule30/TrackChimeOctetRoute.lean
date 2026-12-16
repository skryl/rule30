import Rule30.TrackChimeOctetAlarm

/-! Doubled transit delay ensures every proposed arrival lands in an
even block. This is a timing lemma, with no physical channel assumed. -/
namespace Rule30.TrackChime.Cycle.Board
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Beat (Routed)
set_option Elab.async false

variable {P w : Word} {H : Prop} {n : Nat} (a : Board P w)

def slowDelivery (lag i : Nat) := a.delivery ((a.pin i).toNat+2*lag) i
def slowReceived (lag t : Nat) := ∃i,a.bit i=true ∧ a.slowDelivery lag i=t

theorem slowIncreasing (h : Latch.Emitter P w H) (lag : Nat) {i j : Nat} (g : i<j) :
    a.slowDelivery lag i<a.slowDelivery lag j := by
  have := a.ordered h g
  unfold slowDelivery delivery TrackUniform.turn
  omega

theorem evenGrid (h : Latch.Emitter P w H) (lag i : Nat) :
    ∃n,Trio.date 0 (2*n)=a.slowDelivery lag i := by
  have l : 4194304 ∣ (TrackUniform.gate P w).P := by
    rw [TrackUniform.period,TrackTriplet.ticks]
    exact Nat.dvd_mul_left_of_dvd (by
      rw [show 192*P.length+284=22+(192*P.length+262) by omega,Nat.pow_add]
      exact Nat.dvd_mul_right (2^22) _) _
  have e : 4194304 ∣ a.tick i := by
    rw [a.date h]
    exact Nat.dvd_mul_right_of_dvd l _
  refine ⟨a.slowDelivery lag i/4194304,?_⟩
  unfold Trio.date slowDelivery delivery TrackUniform.turn
  omega

/-- The map is an existential witness for a change of time coordinate
in the proof. It is never used by the relay or the receiver. -/
theorem slowMatching (h : Latch.Emitter P w H) (lag : Nat) :
    ∃f,Routed (TrackTriplet.pulses P w (adjust w)) (a.slowReceived lag) f := by
  classical
  let start := TrackTriplet.arrival P w (adjust w)
  let b := a.slowDelivery lag
  let f := fun t => if r : ∃i,start i=t then b (Classical.choose r) else 0
  have unique (i j : Nat) (r : start i=start j) : i=j := by
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have : start i<start j := TrackTriplet.growing _ _ _ lt
      omega
    · exact eq
    have : start j<start i := TrackTriplet.growing _ _ _ gt
    omega
  have act (i : Nat) : f (start i)=b i := by
    have r : ∃k,start k=start i := ⟨i,rfl⟩
    dsimp only [f]
    rw [dif_pos r,unique _ _ (Classical.choose_spec r)]
  refine ⟨f,?_,?_,?_⟩
  · rintro _ _ ⟨i,_,rfl⟩ ⟨j,_,rfl⟩ l
    rw [act i,act j]
    exact a.slowIncreasing h lag (TrackTriplet.reflects l)
  · rintro _ ⟨i,_,rfl⟩
    rw [act i]
    exact a.aligned h _ i
  intro t
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [a.read h] at v
    exact ⟨_,⟨i,v,rfl⟩,act i⟩
  rintro ⟨_,⟨i,v,rfl⟩,rfl⟩
  exact ⟨i,by rw [a.read h];exact v,(act i).symm⟩

theorem slowDetect (h : Latch.Emitter P w H) (lag : Nat) :
    TrackChime.Trio.locked (a.slowReceived lag) ↔ H := by
  obtain ⟨_,r⟩ := a.slowMatching h lag
  rw [TrackChime.Trio.transport r,TrackTriplet.raw]
  exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

end Rule30.TrackChime.Cycle.Board
