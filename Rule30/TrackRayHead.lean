import Rule30.TrackRaySite

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {u : Word} {t k j : Nat} {b : Bool} {v : Word}

theorem depthOf (e : index (epoch u+t)=TrackBeacon.clock.tap k) : length u t=depth k := by
  rw [index,tap,tap] at e
  unfold length;omega

theorem hits (e : epoch u+t=launch j (b::v)) :
    length u (t+2^j)=depth (if b then j+3 else j+1) ∧
    length u (t+3*2^j)=depth (if b then j+1 else j+3) := by
  constructor <;> apply depthOf <;> rw [←Nat.add_assoc,e]
  · cases b
    · exact fall j v
    rw [TrackNeedle.short,indexed];rfl
  cases b
  · rw [long,indexed];rfl
  exact rise j v

def Test (u : Word) (t j : Nat) (b : Bool) :=
  let x := run (encode u) t
  view x (tip u t) (depth (j+1))=b ∧
    Contact x (site u t j) (delay j) (!b) (carrier j)

theorem read (l : length u t=depth (if b then j+3 else j+1)) : Test u t j b := by
  have d := growing (show j+1<j+3 by omega)
  have x := denied u t
  have g : depth (j+1)≤length u t := by rw [l];split <;> omega
  have m := meet g
  cases b
  · have a : length u t=depth (j+1) := l
    rw [decide_eq_true a] at m
    rw [a] at x
    exact ⟨x.2.1,m⟩
  have y : depth (j+1)<length u t := by simpa [l] using d
  rw [decide_eq_false (show length u t≠depth (j+1) by omega)] at m
  have k := x.2.2 _ (Nat.zero_le _) y
  exact ⟨by cases f : view (run (encode u) t) (tip u t) (depth (j+1)) <;> simp_all,m⟩

theorem dual (e : epoch u+t=launch j (b::v)) :
    Test u (t+2^j) j b ∧ Test u (t+3*2^j) j (!b) := by
  have g := hits e
  exact ⟨read g.1,read (by rw [g.2];cases b <;> rfl)⟩

end Rule30.TrackRay
