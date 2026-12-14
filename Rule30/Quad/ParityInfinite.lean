import Rule30.Quad.ParityFresh

/-!
One fixed site outside a six-bit input has direct influence at
arbitrarily late visits. Each comparison edits one site once and
then follows Rule 30 for all time. The rightmost difference reaches
arbitrarily large addresses. The input may also be arbitrarily
large if the fixed site need not lie beyond the input.
-/
namespace Rule30.Quad.Parity.Choice
open Compact (processor alarm)
open Station (Ready)
open Fresh (assign)

variable {x : Row} {t d j : Nat}

def Consequences (x : Row) (t d j : Nat) :=
  let u := run x (t-d)
  let v := toggle u ↑j
  d≤t ∧
  (∀ k, v k≠u k ↔ k=↑j) ∧
  run v d 1=(!(run x t 1)) ∧
  (alarm.fires (run v d) ↔ ¬alarm.fires (run x t)) ∧
  Ready (run v (d+237)) processor (run x t 1) ∧
  Window (run v (d+271)) ∧
  ∀ m, Rightmost (run x (t+m)) (run v (d+m)) (↑j+↑(d+m))

theorem Sensitive.exact (h : Sensitive x t d j) : Consequences x t d j := by
  let u := run x (t-d)
  let v := toggle u ↑j
  have k : Rightmost u v ↑j := by
    constructor
    · simp [v,toggle,assign]
    intro i hi
    rw [show v=toggle u ↑j by rfl,toggle,assign,if_neg (by omega)]
  have changed (i : Int) : v i≠u i ↔ i=↑j := by
    by_cases e : i=↑j <;> simp [v,toggle,assign,e]
  have r : Ready (run (run v d) 237) processor (run x t 1) ∧
      Window (run (run v d) 271) := h.2.restore
  rw [←run_add,←run_add] at r
  refine ⟨h.1,changed,h.2.2.2,h.2.detector,r.1,r.2,?_⟩
  intro m
  have z := k.after (d+m)
  unfold u at z
  rw [←run_add,show (t-d)+(d+m)=t+m by have := h.1;omega] at z
  exact z

def Often (a d j : Nat) := ∀ b, ∃ n, b<n ∧ Sensitive (seed a) (date n) d j

theorem infinitely (a : Nat) : Often a 11 8 ∨ Often a 19 15 := by
  by_cases e : Often a 11 8
  · exact Or.inl e
  right
  unfold Often at e
  obtain ⟨k,h⟩ := Classical.not_forall.mp e
  intro b
  refine ⟨k+b+2,by omega,?_⟩
  exact (adjacent a (k+b)).resolve_left (fun q => h ⟨k+b+1,by omega,q⟩)

theorem beyond {a : Nat} (lt : a<64) :
    ∃ d j : Nat, ((d=11 ∧ j=8) ∨ (d=19 ∧ j=15)) ∧
      (∀ k≥(j:Int), seed a k=false) ∧
      ∀ b : Nat, ∃ n, b<date n-d ∧ Consequences (seed a) (date n) d j := by
  have use {d j : Nat} (h : Often a d j) (u : d≤19) (v : 8≤j) :
      (∀ k≥(j:Int), seed a k=false) ∧
      ∀ b : Nat, ∃ n, b<date n-d ∧ Consequences (seed a) (date n) d j := by
    constructor
    · intro k hk
      rw [show k=2+↑(k-2).toNat by omega,←word]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt
        (Nat.pow_le_pow_right (show 0<2 by decide) (show 6≤(k-2).toNat by omega)))
    intro b
    obtain ⟨n,hn,hn'⟩ := h b
    exact ⟨n,by unfold date;omega,hn'.exact⟩
  rcases infinitely a with h|h
  · exact ⟨11,8,by decide,use h (by decide) (by decide)⟩
  exact ⟨19,15,by decide,use h (by decide) (by decide)⟩

end Rule30.Quad.Parity.Choice
