import Rule30.HiddenTileOakDetector

/-! The same literal word for a finite succession of cards with a
terminal continuation on stock. There are no scheduled observations. -/
namespace Rule30.HiddenTile.Oak
open Ash (period probe sample)
open Rotor.Front.Pair.Compass (stock)
set_option maxRecDepth 4096

def SignalsUntil (r : Nat → Row) (b : Nat → Bool) (n : Nat) :=
  (∀k<n,∀t,t≤121714 → r (period*k+12967+t) station=wave (b k) t) ∧
    ∀t,r (period*n+12967+t) station=wave (b n) t

variable {r : Nat → Row} {b : Nat → Bool} {t n k : Nat}

theorem SignalsUntil.last (a : SignalsUntil r b n) (f : found r t) (l : anchor n≤t) :
    t=anchor n+45 ∧ b n=true := by
  have h (i : Nat) (hi : i<8) : wave (b n) (t-anchor n+i)=part i := by
    have e : period*n+12967+(t-anchor n+i)=t+i := by unfold anchor at *;omega
    rw [←a.2,e]
    exact f _ (by omega)
  obtain ⟨g,m⟩ := anchored h
  exact ⟨by omega,g⟩

theorem SignalsUntil.frame (a : SignalsUntil r b n) (l : k≤n) :
    interval r k (b k) := by
  rcases Nat.lt_or_eq_of_le l with h|rfl
  · exact a.1 k h
  exact fun i _ => a.2 i


theorem SignalsUntil.decode (a : SignalsUntil r b n) :
    found r t ↔ ∃k,k≤n ∧ t=anchor k+45 ∧ b k=true := by
  constructor
  · intro f
    by_cases last : anchor n≤t
    · exact ⟨n,Nat.le_refl n,a.last f last⟩
    obtain ⟨k,l,h⟩ := synced (a.frame (Nat.zero_le _)) f
    have e : k<n := by unfold anchor period at *;omega
    exact ⟨k,Nat.le_of_lt e,
      beforeNext (a.frame (by omega)) (a.frame (by omega)) f l h⟩
  rintro ⟨k,l,rfl,g⟩
  exact positive (g ▸ a.frame l)

theorem Ready.decode {x : Row} {m : Menu} (a : Ready m 0 x) :
    found (run x) t ↔ ∃k,t=period*k+13012 ∧ marked x k := by
  rw [a.signals.decode]
  simp only [a.event,anchor,Nat.add_assoc]

theorem delayed (n t : Nat) :
    found (run (launchAt n)) t ↔ ∃k,n≤k ∧ t=period*k+13012 := by
  rw [(initial n).1.decode]
  simp only [reached,and_comm]

theorem first (n t : Nat) :
    found (run (launchAt n)) t ∧ (∀i<t,¬found (run (launchAt n)) i) ↔
      t=period*n+13012 := by
  simp only [delayed,period]
  constructor
  · rintro ⟨⟨k,a,h⟩,e⟩
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun l => e _ l ⟨n,by omega,rfl⟩)) (by omega)
  rintro rfl
  exact ⟨⟨n,by omega,rfl⟩,by rintro i l ⟨k,a,h⟩;omega⟩

end Rule30.HiddenTile.Oak
