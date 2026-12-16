import Rule30.QuickLibrarySteerDuetRead

namespace Rule30.Quick.Seven.Library.Steer.Duet
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000

/-! Unscheduled stationary readout. A third, escaping,
register keeps this same receiver quiet forever. -/

def flight (s : Bool) (j : Int) :=
  let n := (j-↑(lower s)).toNat
  period s*(n/distance s)+date s (n%distance s)

variable {x : Row} {j : Int} {s b : Bool} {t k : Nat}

theorem Send.arrives (h : Send x j s) (l : ↑(lower s)≤j) :
    First x s (flight s j) := by
  let n := (j-↑(lower s)).toNat
  let i : Fin (distance s) :=
    ⟨n%distance s,Nat.mod_lt _ (by cases s <;> decide)⟩
  apply h.first i (n/distance s)
  have a := Nat.mod_add_div n (distance s)
  dsimp only [i]
  unfold n at *
  omega

theorem First.unique (g : First x s t) (h : First x b k) : s=b ∧ t=k := by
  have e : t=k := by
    rcases Nat.lt_trichotomy t k with a|a|a
    · have := g.1.symm.trans (h.2 t a)
      contradiction
    · exact a
    have := h.1.symm.trans (g.2 k a)
    contradiction
  subst k
  exact ⟨Option.some.inj (g.1.symm.trans h.1),rfl⟩

theorem Send.symbol (h : Send x j s) (l : ↑(lower s)≤j) :
    (∃t,First x b t) ↔ b=s := by
  constructor
  · rintro ⟨t,g⟩
    exact (g.unique (h.arrives l)).1
  rintro rfl
  exact ⟨_,h.arrives l⟩

theorem escape (h : Present x j true) (l : 11≤j) (t : Nat) :
    read (run x t)=none := by
  have q := h.repeat (t/11)
  change Present (run x (11*(t/11))) (j+1*↑(t/11:Nat)) true at q
  rw [show t=11*(t/11)+t%11 by omega,run_add,read,if_pos]
  rw [q.shield _ _ (by omega),q.shield _ _ (by omega)]
  unfold wall base;congr 2;omega

end Rule30.Quick.Seven.Library.Steer.Duet
