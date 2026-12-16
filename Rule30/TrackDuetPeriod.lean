import Rule30.TrackDuetFilm

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000

abbrev blockTime : Nat := 524288
abbrev scale : Nat := 8*blockTime
def unit (k : Nat) := scale*2^(3*k)

theorem wide (k : Nat) : 8*blockTime≤unit k :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem aligned (k : Nat) : blockTime∣unit k :=
  Nat.dvd_trans (Nat.dvd_mul_left _ 8) (Nat.dvd_mul_right scale _)

variable {D : Dates} {x : Row} {t : Nat}

theorem noCross (h : Schedule D) (l : blockTime∣t) :
    ∀i,t<i → i<t+blockTime → ¬Fire D i := by
  rintro i b c ⟨k,e⟩
  obtain ⟨m,q⟩ := h.aligned k
  obtain ⟨n,f⟩ := l
  unfold blockTime at *;omega

theorem ready (h : Schedule D) (g : Ready x (slot 0)) (l : blockTime∣t) :
    ∃m,Ready (before x D t) m := by
  obtain ⟨n,rfl⟩ := l
  induction n with
  | zero => rw [Nat.mul_zero,before];exact ⟨_,g⟩
  | succ n ih =>
    obtain ⟨m,y⟩ := ih
    have b := noCross h (Nat.dvd_mul_right blockTime n)
    rw [Nat.mul_succ]
    by_cases f : Fire D (blockTime*n)
    · rw [leave x f (by decide) b];exact ⟨_,y.after true⟩
    rw [stretch x (fun t w a => by
      rcases Nat.eq_or_lt_of_le w with r|r
      · rw [←r];exact f
      exact b _ r a)]
    exact ⟨_,y.next⟩

def Band (D : Dates) (T : Nat) :=
  ∀t,T≤t → t≤4*T → ¬Fire D t

theorem quiet {T : Nat} (h : Band D T) (x : Row) (w : T≤t) (v : t+n≤4*T) :
    before x D (t+n)=run (before x D t) n := by
  exact stretch x (fun s g f => h _ (by omega) (by omega))

end Rule30.TrackDuet
