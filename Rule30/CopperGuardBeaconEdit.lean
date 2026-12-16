import Rule30.CopperGuardBeaconReader

/-!
One diagnostic physical flip at a contact preserves the rank,
reverses the raw signal and excludes every parse with the old
head. This is a counterfactual, outside the autonomous run.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (bits)
open CTS (Program)
open Pulse (Word)
open GuardSentinel (socket seed film whenAt)

variable (c : Clock)

theorem identified {x : Row} {j k : Nat} (a : aligned c x j=true)
    (b : aligned c x k=true) : j=k := by
  have h {m n : Nat} (g : aligned c x m=true) (e : aligned c x n=true) (l : m≤n) :
      n=m := by
    apply (rank c _ [] _).mp
    apply (c.band _ _ _).mpr
    intro i s f
    have z : c.tap (n+1)≤c.tap (m+1) := by
      rcases Nat.eq_or_lt_of_le l with rfl|u
      · exact Int.le_refl _
      exact Int.le_of_lt (c.decreasing (by omega))
    exact (((c.band _ _ _).mp e) i (Int.lt_of_le_of_lt z s) f).symm.trans
      (((c.band _ _ _).mp g) i s f)
  rcases Nat.le_total j k with l|l
  · exact (h a b l).symm
  exact h b a l

theorem alignedHead {x : Row} {k m : Nat} {v : Word} (a : parse c m x k v=true) :
    aligned c x k=true ∧ x (c.tap (k+1))=v.headD true := by
  have g := (c.band _ _ _).mp a
  have l := c.decreasing (show k+1<bits c m k v by unfold bits;omega)
  constructor
  · apply (c.band _ _ _).mpr
    have d := (c.band _ _ _).mp ((rank c k v k).mpr rfl)
    exact fun i s e => (g _ (Int.lt_trans l s) e).trans (d _ s e)
  exact (g _ l (by unfold Clock.tap;omega)).trans (rawHead c _ _)

theorem single {x : Row} {k : Nat} (a : aligned c x k=true) :
    raised c x ↔ x (c.tap (k+1))=true := by
  constructor
  · rintro ⟨j,b,h⟩
    obtain rfl := identified c a b
    exact h
  exact fun h => ⟨k,a,h⟩

theorem switch {x y : Row} {k : Nat} (a : aligned c x k=true)
    (e : Rightmost y x (c.tap (k+1))) :
    aligned c y k=true ∧ (raised c y ↔ ¬raised c x) ∧
      ∀ m j v,parse c m y j v=true → v.headD true≠x (c.tap (k+1)) := by
  have b : aligned c y k=true := (c.band _ _ _).mpr
    (fun i h s => (e.2 i h).trans (((c.band _ _ _).mp a) i h s))
  refine ⟨b,?_,?_⟩
  · rw [single c b,single c a,Bool.eq_not_of_ne e.1]
    simp
  intro m j v h
  obtain ⟨l,g⟩ := alignedHead c h
  obtain rfl := identified c b l
  rw [←g]
  exact e.1

variable (p : Program) (w : Word)

def edit (k u : Nat) : Row := fun i =>
  let t := whenAt p w u
  let position (j : Int) := j-(socket p w).station+↑t
  Copper.flip (run (seed p w) t) (position ((board p w).tap (k+1))) (position i)

theorem veto {k u : Nat} (h : Visit p w k u) :
    let x := edit p w k u
    let a := board p w
    aligned a x k=true ∧ (raised a x ↔ ¬on p w u) ∧
      ∀ m j v,parse a m x j v=true → v.headD true≠film p w u (a.tap (k+1)) := by
  apply switch
  · exact (alignedHead _ (allCommands p w h).1).1
  constructor
  · rw [edit,Copper.flip,if_pos rfl]
    exact (show ∀ b : Bool, (!b)≠b by decide) _
  intro i l
  simp only [edit,Copper.flip]
  split
  · omega
  rfl

end Rule30.Copper.GuardBeacon
