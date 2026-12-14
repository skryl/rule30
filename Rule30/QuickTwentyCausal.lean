import Rule30.QuickTwentyResult

/-!
One physical cell chooses the order of two later decisions. After
a diagnostic change to the phase-seven latch, both alternatives
continue indefinitely on the same twenty-tick clock.
-/
namespace Rule30.Quick.Seven.Repeater
open Twenty (Decision Runs token Choice answer latch index)

def inject (z : Row) (d : Nat) (v : Bool) := put (run z (d+7)) v

structure Route (z : Row) (v : Bool) : Prop where
  stored : z 2=v
  first : Choice (run z 1) v
  next : answer (run z 13)=(!v)
  second : Choice (run z 21) (!v)
  timing : ∀ t, t<33 → ((token false).fires (run z t) ↔ t=if v then 2 else 22)
  ongoing : Runs (run z 33)

structure Switch (z : Row) (d : Nat) (r : Bool) : Prop extends Programmed z d r where
  latch : (Twenty.latch (index r)).fires (run z (d+7))
  signal : run z (d+7) 2=r
  route : ∀ v, Route (inject z d v) v

private theorem one {z : Row} {v : Bool} (a : Choice z v) (t : Nat) (h : t<12) :
    (token false).fires (run z t) ↔ t=1 ∧ v=true := by
  constructor
  · intro e
    exact ((a.exact _ (by omega)).mp (.inr e)).resolve_right (by omega)
  rintro ⟨rfl,e⟩
  exact a.extra.mpr e

private theorem causal {x : Nat} {r : Bool} (b : Twenty.Bridge x r) (v : Bool) :
    Route (put (run (Twenty.row x) 7) v) v := by
  let z := put (run (Twenty.row x) 7) v
  have first : Choice (run z 1) v := by
    have m := (Twenty.decision b.1).edit v
    rw [Twenty.placement b] at m
    exact m
  have next := Twenty.flip_result b v
  change answer (run z 13)=_ at next
  have c : Runs (run z 13) := by
    rw [show 13=1+12 by decide,run_add]
    exact first.continues
  have second : Choice (run z 21) (!v) := by
    obtain ⟨i,d⟩ := c.decision 0
    rw [show 21=13+8 by decide,run_add,←next]
    exact d.path
  refine ⟨rfl,first,next,second,?_,?_⟩
  · intro t h
    change (token false).fires (run z t) ↔ _
    by_cases l : t=0
    · subst t
      refine iff_of_false ?_ (by cases v <;> decide)
      intro e
      have p := (Twenty.match_token.mp e).1 0
      change z 0=Twenty.ground (Twenty.tag false) 0 at p
      unfold z at p
      rw [put,if_neg (by decide),Twenty.timing b.1.1] at p
      exact (show Twenty.clock 7≠Twenty.ground (Twenty.tag false) 0 by decide) p
    by_cases m : t<13
    · rw [show t=1+(t-1) by omega,run_add,one first _ (by omega)]
      cases v <;> simp <;> omega
    rw [show t=13+(t-13) by omega,run_add,c.additional,show (t-13)/20=0 by omega,
      Nat.mul_zero,run,next]
    cases v <;> simp <;> omega
  rw [show 33=21+12 by decide,run_add]
  exact second.continues

variable (n : Nat) (g : Fin 16) (a b : Bool)

theorem switch (u : Nat) : Switch (initial n g a b u) (date n) (Program.value g a b) := by
  have m := (receiver n g a b u).2
  have h := Twenty.seen m.1 0
  simp only [Nat.mul_zero,Nat.zero_add,Twenty.round,Twenty.placement m,m.2.2.1] at h
  rw [show Twenty.stage (index (Program.value g a b))=7 by cases Program.value g a b <;> rfl] at h
  refine ⟨programmed _ _ _ _ _,?_,?_,?_⟩
  · rw [run_add,operating]
    exact h
  · rw [run_add,operating]
    exact Twenty.hold m
  intro v
  rw [inject,run_add,operating]
  exact causal m v

theorem controlled (w : List Bool) :
    Switch ((code n g).row (a::b::w)) (4260+70*n) (Program.value g a b) := by
  rw [encoded,show 4260+70*n=date n by unfold date Jump.time;omega]
  exact switch _ _ _ _ _

end Rule30.Quick.Seven.Repeater
