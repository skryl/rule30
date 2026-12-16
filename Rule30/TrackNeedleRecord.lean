import Rule30.TrackNeedleLength

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

def Record (p : Nat → Int) (t : Nat) := p t<0 ∧ ∀s,s<t → p t<p s

variable {u : Word} (h : u≠[]) {t : Nat}

include h in
theorem after (t : Nat) {r : Nat} (z : epoch u+t=2^r) : base u<r := by
  have a := (origin h).1
  apply Classical.byContradiction;intro v
  have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show r≤base u by omega)
  omega

include h in
theorem newRecord {r : Nat} (z : epoch u+t=2^r) : Record (reading u) t := by
  have a := after h _ z
  unfold Record reading
  rw [z,atPower]
  refine ⟨Int.sub_neg_of_lt (TrackBeacon.clock.decreasing a),?_⟩
  intro s b
  have l : 0<epoch u+s := by have y : 0<epoch u := (Queue.range ..).1;omega
  have e := below _ r l
  have y : ¬2^r∣epoch u+s := fun d => by have := Nat.le_of_dvd l d;omega
  omega

include h in
theorem exactRecord : Record (reading u) t ↔ ∃r,epoch u+t=2^r := by
  constructor
  · intro g
    let r := level (epoch u+t)
    have a : base u<r := by
      have y := g.1
      change TrackBeacon.clock.tap r-TrackBeacon.clock.tap (base u)<0 at y
      rcases Nat.lt_trichotomy (base u) r with e|e|e
      · exact e
      · rw [e] at y;omega
      have := TrackBeacon.clock.decreasing e
      omega
    have b : epoch u≤2^r := Nat.le_trans (Nat.le_of_lt (origin h).2)
      (Nat.pow_le_pow_right (by decide) a)
    have p := odd (epoch u+t) (by have y : 0<epoch u := (Queue.range ..).1;omega)
    obtain ⟨m,z⟩ := p
    change epoch u+t=2^r*(2*m+1) at z
    have d := Nat.mul_le_mul_left (2^r) (show 1≤2*m+1 by omega)
    rw [Nat.mul_one] at d
    refine ⟨r,?_⟩
    by_cases e : epoch u+t=2^r
    · exact e
    have x := g.2 (2^r-epoch u) (by omega)
    unfold reading at x
    rw [Nat.add_sub_of_le b,atPower] at x
    change TrackBeacon.clock.tap r-anchor u<TrackBeacon.clock.tap r-anchor u at x
    omega
  rintro ⟨r,z⟩
  exact newRecord h z

theorem between {r s : Nat} (l : 2^r<s) (b : s<2*2^r) : ¬∃k,s=2^k := by
  rintro ⟨k,rfl⟩
  rcases Nat.lt_or_ge r k with y|y
  · have a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show r+1≤k from y)
    rw [Nat.pow_succ] at a;omega
  have a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) y
  omega

end Rule30.TrackNeedle
