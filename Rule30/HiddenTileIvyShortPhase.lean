import Rule30.HiddenTileIvyShortStock

/-! For a lag between turns every pair of bits is present at some fixed phase in every turn. -/
namespace Rule30.HiddenTile.Ivy.Short
open Willow (Slot older)
open Twig (rhythm state)
open Rotor.Front.Pair.Compass (bit)

variable {x : Row} {i : Slot} {t u q k d : Nat}

def Both (x : Row) (d : Nat) (a b : Bool) :=
  ∃v,∀k,run x (period*k+v) 0=a ∧ run x (period*k+v+d) 0=b

theorem small (g : Ready x rhythm i) (a b : Bool) (l : 0<d) (h : d≤97472) (q : Nat) :
    Both x (d+period*q) a b := by
  obtain ⟨u,m,p⟩ := everyPair a b l
  refine ⟨gate+u,fun k => ?_⟩
  rw [show period*k+(gate+u)+(d+period*q)=period*(k+q)+gate+(u+d) by unfold period;omega,
    ←Nat.add_assoc,g.waveAt _ _ (by unfold horizon;omega),g.waveAt _ _ (by unfold horizon;omega)]
  exact p _ _

theorem large (g : Ready x rhythm i) (a b : Bool) (l : 97472<d) (h : d<period) (q : Nat) :
    Both x (d+period*q) a b := by
  obtain ⟨u,m,p⟩ := everyPair b a (by omega : 0<period-d)
  refine ⟨gate+(u+(period-d)),fun k => ?_⟩
  unfold period at h
  rw [show period*k+(gate+(u+(period-d)))+(d+period*q)=period*(k+q+1)+gate+u by
    unfold period;omega,←Nat.add_assoc,
    g.waveAt _ _ (by unfold horizon period;omega),g.waveAt _ _ (by unfold horizon;omega)]
  exact And.symm (p _ _)


theorem shifted (g : Ready x rhythm i) (a b : Bool) (l : d%period≠0) :
    Both x d a b := by
  by_cases h : d%period≤97472
  · exact (Nat.mod_add_div d period) ▸ small g a b (Nat.pos_of_ne_zero l) h (d/period)
  have e := large g a b (Nat.lt_of_not_ge h) (Nat.mod_lt _ (by decide)) (d/period)
  rwa [Nat.mod_add_div] at e

theorem aligned (g : Ready x rhythm i) (a : Bool) (q : Nat) : Both x (period*q) a a := by
  obtain ⟨u,m,p⟩ := equalBits a (d:=0) (by decide)
  refine ⟨gate+u,fun k => ?_⟩
  rw [show period*k+(gate+u)+period*q=period*(k+q)+gate+u by unfold period;omega,
    ←Nat.add_assoc,g.waveAt _ _ (by unfold horizon;omega),g.waveAt _ _ (by unfold horizon;omega)]
  exact p _ _

end Rule30.HiddenTile.Ivy.Short
