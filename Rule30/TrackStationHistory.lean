import Rule30.TrackStationNotice

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

def History (B C : Board) (n : Nat) :=
  B.initial=C.initial ∧ ∀t,t≤n → ∃d,EndAt B t d ∧ EndAt C t d

variable {B C : Board} {t n d i : Nat}

theorem EndAt.admit (e : EndAt B t d) : Pass B i t ↔ i≤d := by
  constructor
  · exact fun h => Nat.le_of_not_lt fun g => Bool.noConfusion ((h _ g).symm.trans e.2.1)
  intro h j v
  have p := e.2.2 j (Nat.zero_le _) (by omega)
  cases f : bit B t j <;> simp_all

theorem History.cut (h : History B C n) (l : t≤n) : History B C t :=
  ⟨h.1,fun s e => h.2 s (Nat.le_trans e l)⟩

theorem History.ending (h : History B C n) (l : t≤n) : EndAt B t i ↔ EndAt C t i := by
  obtain ⟨d,a,b⟩ := h.2 t l
  constructor
  · intro f;rw [First.unique f a];exact b
  intro f;rw [First.unique f b];exact a

theorem History.latch (h : History B C n) (l : t≤n) : Known B t i ↔ Known C t i := by
  rw [Known,Known,h.1]
  constructor
  · rintro (f|⟨s,v,w⟩)
    · exact .inl f
    exact .inr ⟨s,v,(h.ending (by omega)).mp w⟩
  rintro (f|⟨s,v,w⟩)
  · exact .inl f
  exact .inr ⟨s,v,(h.ending (by omega)).mpr w⟩

theorem History.fresh (h : History B C n) (l : t≤n) : Fresh B t ↔ Fresh C t := by
  unfold Fresh
  exact exists_congr (fun _ => and_congr (h.ending l) (not_congr (h.latch l)))

theorem History.pass (h : History B C n) (l : t≤n) : Pass B d t ↔ Pass C d t := by
  obtain ⟨i,a,b⟩ := h.2 t l
  exact a.admit.trans b.admit.symm

theorem History.read (h : History B C n) (l : t≤n) (p : Pass B d t) :
    bit B t d=bit C t d := by
  have q := (h.pass l).mp p
  have a := h.pass (d:=d+1) l
  rw [passing,passing,and_iff_right p,and_iff_right q] at a
  exact Bool.eq_iff_iff.mpr a

end Rule30.TrackStation
