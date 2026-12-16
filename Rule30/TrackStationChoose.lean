import Rule30.TrackStationAhead

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

def Pass (B : Board) (d t : Nat) := ∀i,i<d → bit B t i=true

variable {B : Board} {s t a c d f e g m n : Nat} {b y : Bool}

theorem passing (B : Board) (d t : Nat) :
    Pass B (d+1) t ↔ Pass B d t ∧ bit B t d=true := by
  constructor
  · exact fun h => ⟨fun i l => h _ (by omega),h _ (by omega)⟩
  rintro ⟨u,v⟩ i l
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with z|z
  · exact u _ z
  subst i;exact v

theorem reaches (u : Word) (j : Nat) :
    Pass (place u) (depth j)=(fun t => reading u t≤front u j) := by
  funext t;apply propext
  have w := terminal u t
  have l : reading u t≤front u j ↔ depth j≤TrackRay.length u t := by
    rw [reading,front,index,TrackRay.tap,TrackRay.tap,TrackRay.length];omega
  rw [l]
  constructor
  · intro h
    exact Nat.le_of_not_lt (fun g => Bool.noConfusion ((h _ g).symm.trans w.2.1))
  intro h i v
  have p := w.2.2 i (Nat.zero_le _) (by omega)
  cases r : bit (place u) t i <;> simp_all

/-- On the first arrival at the front, read the next occupied site.
A high head takes that very ray. A low waits one further arrival here. -/
def Choose (B : Board) (s f a : Nat) (b : Bool) (d n : Nat) :=
  First (Pass B f) (s+1) a ∧
    (∃z,Next B a f z ∧ Pass B z a ∧ b=bit B a z ∧
      (if b then d=a else First (Pass B z) (a+1) d)) ∧
    EndAt B d n

theorem Choose.unique (v : Choose B s f a b d n) (w : Choose B s f c y e g) :
    a=c ∧ b=y ∧ d=e ∧ n=g := by
  obtain ⟨u,i,x⟩ := v
  obtain ⟨u',i',x'⟩ := w
  have := u.unique u';subst c
  obtain ⟨p,z,_,l,h⟩ := i
  obtain ⟨q,z',_,l',h'⟩ := i'
  have := First.unique z z';subst q
  have := l.trans l'.symm;clear l';subst y
  have : d=e := by
    cases b
    · exact First.unique h h'
    simp only [if_true] at h h'
    exact h.trans h'.symm
  subst e
  exact ⟨rfl,rfl,rfl,First.unique x x'⟩

end Rule30.TrackStation
