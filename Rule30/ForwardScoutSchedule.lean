import Rule30.ForwardScoutFlight

/-!
After reaching the waiting pair's ray, try on the first subsequent
strobe. Ignore intervening strobes while a scout is active. If it
fails, start a fresh one at the source on the next strobe. The
number of simultaneous scouts never grows with h.
-/
namespace Rule30.ForwardScout
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardTandem (Film)
open ForwardLocal (within)

/-- Times are proof indices. A fixed-period clock supplies the strobe. -/
def Next (d u k : Nat) := u<budget d k ∧ ∀ i<k, budget d i≤u

inductive Patrol (L : Film) (t d h : Nat) (l : Bool) : Nat → Nat → Prop
  | hear {u k} : Next d u k → hit h l (L (t+k)) → Patrol L t d h l u k
  | retry {u k i n} : Next d u k → miss h l (L (t+k)) i →
      Patrol L t d h l (budget d k+i) n → Patrol L t d h l u n

variable {d u k j t n h : Nat} {L : Film} {l : Bool}

theorem Next.pos (s : Next d u k) : 0<k := by
  have a := s.1
  by_cases e : k=0
  · simp [e,budget] at a
  omega

theorem Next.unique (s : Next d u k) (z : Next d u j) : k=j := by
  by_cases a : j<k
  · have e := s.2 _ a
    have q := z.1
    omega
  by_cases a : k<j
  · have e := z.2 _ a
    have q := s.1
    omega
  omega

theorem upcoming (v : u<budget d n) : ∃ k, Next d u k ∧ k≤n := by
  induction n with
  | zero => simp [budget] at v
  | succ n ih =>
    by_cases z : u<budget d n
    · obtain ⟨k,a,b⟩ := ih z
      exact ⟨k,a,by omega⟩
    exact ⟨n+1,⟨v,fun i hi => Nat.le_trans (within d (show i≤n by omega)) (by omega)⟩,
      Nat.le_refl _⟩

theorem Patrol.unique (f : Patrol L t d h l u k) (g : Patrol L t d h l u j) : k=j := by
  induction f generalizing j with
  | hear f a =>
    cases g with
    | hear g _ => exact f.unique g
    | retry g b _ =>
      obtain rfl := f.unique g
      exact False.elim (hit_not_miss a b)
  | retry f a _ ih =>
    cases g with
    | hear g b =>
      obtain rfl := f.unique g
      exact False.elim (hit_not_miss b a)
    | retry g b z =>
      obtain rfl := f.unique g
      obtain rfl := miss_unique a b
      exact ih z

/-- A failed attempt can straddle later strobes. It suffices that
it ends strictly before the launch of the first successful scout. -/
theorem schedule (early : u<budget d n) (v : hit h l (L (t+n)))
    (cut : ∀ k, 0<k → k<n → ∃ i, miss h l (L (t+k)) i ∧ budget d k+i<budget d n) :
    Patrol L t d h l u n := by
  have go (fuel : Nat) : ∀ z, z<budget d n → budget d n≤z+fuel → Patrol L t d h l z n := by
    induction fuel with
    | zero => intro z a b; omega
    | succ f ih =>
      intro z a b
      obtain ⟨k,s,r⟩ := upcoming a
      by_cases e : k=n
      · subst k
        exact .hear s v
      obtain ⟨i,m,c⟩ := cut k s.pos (by omega)
      have w := s.1
      exact .retry s m (ih _ c (by omega))
  exact go (budget d n) u early (by omega)

end Rule30.ForwardScout
