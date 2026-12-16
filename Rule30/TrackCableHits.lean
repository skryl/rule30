import Rule30.TrackCableCode

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)

abbrev Line := Nat → Prop

def Regular (L : Line) (u : Word) (j a : Nat) :=
  ∀t,a≤t → (L t ↔ 2^j∣epoch u+t)

/-- Counting incoming packets starting from the opening. The
physical residue advances once modulo eight per incoming packet. -/
inductive Count (L : Line) (a : Nat) : Nat → Nat → Prop where
  | zero : Count L a 0 a
  | next {k t s : Nat} (p : Count L a k t) (f : First L (t+1) s) :
      Count L a (k+1) s

def divide (L : Line) (a t : Nat) := ∃k,Count L a (8*k) t

variable {L : Line} {u : Word} {j a t s k : Nat}

theorem Regular.again (g : Regular L u j a) (l : a≤t) (v : 2^j∣epoch u+t) :
    First L (t+1) (t+2^j) := by
  have w := sampleAt u j (Nat.le_refl t) (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) v
  refine ⟨w.1,(g _ (by omega)).mpr ((low ..).mp w.2.1),?_⟩
  intro i f y z
  exact w.2.2 _ f y ((low ..).mpr ((g _ (by omega)).mp z))

theorem Count.unique (g : Count L a k t) (h : Count L a k s) : t=s := by
  induction g generalizing s with
  | zero => cases h;rfl
  | next _ f ih =>
    cases h with
    | next p y =>
      have := ih p
      subst_vars
      exact f.unique y

theorem Regular.nth (g : Regular L u j a) (l : a≤s) (e : 2^j∣epoch u+s) (k : Nat) :
    Count L s k (s+2^j*k) := by
  induction k with
  | zero => simpa using (Count.zero (L:=L) (a:=s))
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact .next ih (g.again (by omega) (by
      rw [←Nat.add_assoc]
      exact Nat.dvd_add e (Nat.dvd_mul_right ..)))

theorem forwarded (g : divide L a t) : a≤t := by
  obtain ⟨i,v⟩ := g
  generalize 8*i=k at v
  induction v with
  | zero => omega
  | next _ f ih => have := f.1;omega

end Rule30.TrackCable
