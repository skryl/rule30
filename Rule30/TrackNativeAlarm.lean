import Rule30.TrackNativeSweep

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

def New (u : Word) (a : Nat) := Admitted u a ∧ ∃d,Low u a d ∧ ¬Seen u a d

variable {u : Word} (h : u≠[]) {a j k : Nat} {b : Bool} {v : Word}

include h in
theorem fresh (w : Admitted u a) (g : Low u a j) :
    ¬Seen u a j ↔ ∃i,a=2^i := by
  have v := g.unique (scan h w)
  have z := large h (admitted w)
  rw [latch h w g,show 2*pad u+j=depth u (level a) by unfold stopDepth at v;omega]
  exact TrackSeed.fresh w.1

theorem live (k : Nat) (g : u.length≤k) (v : Word) :
    Admitted u (launch (3*k) v) := by
  have p := (Queue.range (3*k) v).1
  exact ⟨p,(eligible p).mpr (by rw [rank (indexed ..)];omega)⟩

include h in
theorem terminal (g : u.length≤k) :
    New u (launch (3*k) v) ↔ v=[] := by
  have l := live k g v
  constructor
  · rintro ⟨_,_,p,z⟩
    have e := (fresh h l p).mp z
    cases v with
    | nil => rfl
    | cons b v => exact False.elim (thin (TrackNeedle.full ..).1 (strict ..) e)
  rintro rfl
  have z := scan h l
  exact ⟨l,_,z,(fresh h l z).mpr ⟨_,Queue.vacant _⟩⟩

theorem read (w : Admitted u a) (r : Trial u a j b) :
    raw u a (stopDepth u (j+1))=b ∧ Admitted u a := by
  have q : boundary u a-↑(stopDepth u (j+1))=start u a j ∨
      depth u (j+1)<2*pad u := by
    unfold start boundary stopDepth;omega
  rcases q with z|z
  · rw [raw,z];exact ⟨r.literal,w⟩
  have v := r.contact.time
  unfold flight gap at v;omega

include h in
theorem tests (g : u.length≤k) (v : Word) (b : Bool) :
    let a := launch (3*k) (b::v)
    let F := 2^(3*k)
    Trial u (a+F) (3*k) b ∧ Trial u (a+3*F) (3*k) (!b) ∧
    raw u (a+F) (stopDepth u (3*k+1))=b ∧
    raw u (a+3*F) (stopDepth u (3*k+1))= !b := by
  dsimp only
  obtain ⟨p,q⟩ := dual (wide h g) (v:=v) (b:=b) rfl
  have l := live k g (b::v)
  have e : 2^(3*u.length)∣2^(3*k) := Nat.pow_dvd_pow _ (by omega)
  exact ⟨p,q,(read ⟨Nat.lt_of_lt_of_le l.1 (Nat.le_add_right _ _),Nat.dvd_add l.2 e⟩ p).1,
    (read ⟨Nat.lt_of_lt_of_le l.1 (Nat.le_add_right _ _),Nat.dvd_add l.2 (Nat.dvd_mul_left_of_dvd e _)⟩ q).1⟩

end Rule30.TrackNative
