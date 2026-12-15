import Rule30.ForwardLoomDuelGate

/-! All outcomes allow any continuation above site 28. -/
namespace Rule30.ForwardLoom.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Switch (State splitWord)

set_option exponentiation.threshold 5000

variable {x : Row} {b : State}

theorem Key.prior (h : Key x b) (j : Nat) (l : j<span b) :
    ¬lit (run x j) := by
  by_cases g : j=0
  · subst j;exact h.1.quiet (by decide) (by decide)
  exact (h.path (by omega) (by omega : j≤span b)).1.quiet (by decide) (by omega)

theorem Key.lock (h : Key x .first) : ¬rings x := by
  have shield (t : Nat) (e : 7≤t) :
      Band (run x t) 17 (120+39*↑(t%11)) 12 (Toggle.capture (t%11)) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
    clear e
    induction n with
    | zero =>
      have u := h.path (by decide) (by decide : 7≤span .first)
      refine ⟨u.1,?_⟩
      have a := u.2
      rw [show band .first 7=2^936 ||| 2^1704 ||| 2^1960 ||| 2^2984 ||| 2^3752 ||| 2^4008
        by decide +kernel] at a
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at a
      rcases a with (((((a|a)|a)|a)|a)|a) <;> rw [←a] <;> decide +kernel
    | succ n ih =>
      let t := 7+n
      have v := ih.next (Toggle.sealedStep (by omega))
      rw [show (t%11+1)%11=(t+1)%11 by omega] at v
      apply v.phase
      dsimp [back]
      omega
  rintro ⟨t,g⟩
  by_cases l : t<7
  · exact h.prior t l g
  exact (shield t (by omega)).1.quiet (by decide) (by omega) g

private theorem release {k t u a m : Nat} (s : Band x 17 (120+39*↑t) 12 m)
    (kl : k+5≤12) (loc : center (site 1) u=17+↑k)
    (ph : phase u%143=(120+39*↑t+↑k)%143)
    (low : ∀ i : Fin k, a.testBit i.val=bit (120+39*↑t+↑i.val))
    (mask : ∀ v : Nat,m.testBit v=true →
      v%2^k=a ∧ (flight (u%26)).testBit (v/2^k%32)=true) : Wave x (site 1) u := by
  have g := mask _ s.2
  rw [Register.clip _ _ (by omega : k≤12)] at g
  rw [show 12=k+(12-k) by omega,splitWord x 17 k,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (short ..),Nat.zero_add] at g
  rw [Wave,loc]
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases e : i<17
    · rw [s.1 _ e];apply same;omega
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=17+↑j := ⟨(i-17).toNat,by omega⟩
    rw [←word_bit x 17 (by omega : j<k),g.1,low ⟨j,by omega⟩]
    apply same
    dsimp
    omega
  rw [←Register.clip _ _ (by omega : 5≤12-k)]
  exact g.2

theorem Key.hit (h : Key x .second) : first x 53 := by
  have q : Wave (run x 9) (site 1) 0 := by
    apply release (k:=5) (a:=7) (h.path (by decide) (by decide : 9≤span .second))
      (by decide) (by decide) (by decide) (by decide +kernel)
    intro v z
    rw [show band .second 9=2^519 ||| 2^1031 ||| 2^1671 ||| 2^2055 ||| 2^2567 |||
      2^3079 ||| 2^3719 by decide +kernel] at z
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at z
    rcases z with ((((((z|z)|z)|z)|z)|z)|z) <;> rw [←z] <;> decide +kernel
  exact first.shift (x:=x) (u:=9) (t:=44) (q.signal (by decide)) h.prior

theorem Key.miss (h : Key x .third) : first x 42 := by
  have q : Wave (run x 2) (site 1) 4 := by
    apply release (k:=3) (a:=4) (h.path (by decide) (by decide : 2≤span .third))
      (by decide) (by decide) (by decide) (by decide +kernel)
    intro v z
    rw [band,Nat.testBit_two_pow,decide_eq_true_eq] at z
    rw [←z];decide +kernel
  exact first.shift (x:=x) (u:=2) (t:=40) (q.signal (by decide)) h.prior

end Rule30.ForwardLoom.Duel
