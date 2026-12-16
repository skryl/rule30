import Rule30.CopperGuardSentinelAlias

/-!
A bounded strip riding at speed one cannot intrinsically mark
visits by occurrence. Every genuine visit has arbitrarily late
copies outside the entire visit chain. Absolute tick and cell
indices can keep any prescribed finite modulus.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue.Binary (age)
open Queue.Flare.Focus.Path (state)

theorem rankFixed {k j : Nat} {v : Word}
    (e : age j v%2^(k+1)=2^k) : j=k := by
  rcases Nat.lt_trichotomy j k with b|b|b
  · have a : 2^(j+1) ∣ 2^(k+1) := Nat.pow_dvd_pow 2 (by omega)
    have f : age j v%2^(j+1)=0 := by
      rw [←Nat.mod_mod_of_dvd _ a,e,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 b)]
    rw [Queue.Binary.digit] at f
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) f)
  · exact b
  have a : 2^(k+1) ∣ age j v := Nat.dvd_trans (Nat.pow_dvd_pow 2 b) (Queue.Binary.aligned ..)
  rw [Nat.mod_eq_zero_of_dvd a] at e
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) e.symm)

variable (p : Program) (w : Word)

theorem visitAge {k u : Nat} (a : Visit p w k u) :
    (carrier p w).E+u=age k (state (socket p w).prog (input p w) k).tape := by
  obtain ⟨g,rfl⟩ := authentic p w a
  exact (Queue.Binary.reaches (c:=carrier p w) rfl g).2.1

theorem offChain {k u d : Nat} (a : Visit p w k u) (h : 0<d) (l : 2^(k+1) ∣ d)
    (j : Nat) : ¬Visit p w j (u+d) := by
  intro b
  have s : j=k := by
    apply rankFixed (v:=(state (socket p w).prog (input p w) j).tape)
    obtain ⟨m,rfl⟩ := l
    rw [←visitAge p w b,←Nat.add_assoc,Nat.add_mul_mod_self_left,visitAge p w a,Queue.Binary.digit]
  subst j
  have f := (authentic p w b).2.trans (authentic p w a).2.symm
  omega

theorem replica {k u j d : Nat} (a : Visit p w k u) (g : k≤j)
    (h : 0<d) (l : fixedTap p w j (whenAt p w d)) :
    repeats p w j d ∧ ∀ r, ¬Visit p w r (u+d) := by
  have b := (singlePeriod p w j d).mp l
  exact ⟨b,offChain p w a h
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ((tailPeriod p w j d).mp b))⟩

theorem copies {k u : Nat} (a : Visit p w k u) (j m limit : Nat) (b : 0<m) :
    ∃ d>limit, m ∣ d ∧ m ∣ whenAt p w d ∧ repeats p w j d ∧
      ∀ r, ¬Visit p w r (u+d) := by
  let e := max k j+1
  let d := 2^e*(m*(limit+1))
  have f : limit<d := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans
    (Nat.le_mul_of_pos_left _ b) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  have l (r : Nat) (h : r≤max k j) : 2^(r+1) ∣ d :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by unfold e;omega)) _
  have s : m ∣ d := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right m (limit+1)) _
  exact ⟨d,f,s,Nat.dvd_mul_left_of_dvd s _,(tailPeriod p w j d).mpr (l j (Nat.le_max_right ..)),
    offChain p w a (by omega) (l k (Nat.le_max_left ..))⟩

end Rule30.Copper.GuardSentinel
