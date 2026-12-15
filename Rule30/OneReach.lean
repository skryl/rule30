import Rule30.OneVisit

/-! Every source time is covered and every intermediate pair of raw
rows is accounted for. There is no deadline for the source run. -/
namespace Rule30.One
open Plan (Target)
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (next)
variable (p : Target)

def yes (n : Nat) (w : Word) := Accept (now p n w+1) (entry p n w)

theorem silent (n : Nat) : ¬yes p n [] := by
  obtain ⟨t,d,v,r⟩ := vacant (key p n []) n
  rintro ⟨j,h⟩
  obtain ⟨k,_,f⟩ := r.later v (by nofun) h
  rw [stay _ (.inr rfl)] at f
  contradiction

theorem complete (n : Nat) (w : Word) (l : Valid p n w)
    (h : Halts next p.marked (source p n w)) : yes p n w := by
  obtain ⟨t,h⟩ := h
  induction t generalizing n w with
  | zero => exact marked p n w h
  | succ t ih =>
    by_cases f : p.marked (source p n w)
    · exact marked p n w f
    cases w with
    | nil =>
      have eq : ∀ i, iterateSource next (source p n []) i=source p n [] := by
        intro i
        induction i with
        | zero => rfl
        | succ i k => exact k
      rw [eq] at h
      contradiction
    | cons b u =>
      rw [iterateSource,pop] at h
      exact (step p n b u l f).forward (ih _ _ (valid p n b u l) h)

theorem sound (n : Nat) (w : Word) (l : Valid p n w) (g : yes p n w) :
    Halts next p.marked (source p n w) := by
  obtain ⟨t,g⟩ := g
  induction t using Nat.strongRecOn generalizing n w with
  | ind t ih =>
    by_cases f : p.marked (source p n w)
    · exact ⟨0,f⟩
    cases w with
    | nil => exact False.elim (silent p n ⟨_,g⟩)
    | cons b u =>
      have r := step p n b u l f
      obtain ⟨k,a,h⟩ := r.later (Nat.succ_lt_succ (progress p n b u _)) (by nofun) g
      obtain ⟨j,i⟩ := ih k a _ _ (valid p n b u l) h
      exact ⟨j+1,by rw [iterateSource,pop];exact i⟩

theorem exact_at (n : Nat) (w : Word) (l : Valid p n w) :
    Halts next p.marked (source p n w) ↔ yes p n w :=
  ⟨complete p n w l,sound p n w l⟩

end Rule30.One
