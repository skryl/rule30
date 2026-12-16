import Rule30.CanalAncestryWitness

/-! An acyclic certificate for many forbidden sender prefixes.
All references point to an earlier row. The producer of the table is
outside the proof. Lean checks every split and predecessor. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry

structure Chart where
  item : Nat → Block
  split : Nat → Bool
  ref : Nat → Nat → Nat

namespace Chart
variable {g : Chart} {i n : Nat}

def accepts (g : Chart) (i : Nat) : Bool :=
  let a := g.item i
  if g.split i then
    [false,true].all fun z =>
      let j := g.ref i z.toNat
      decide (j<i) && (g.item j).covers a.phase a.wait (a.width+1) (longer a z)
  else
    decide (0<a.wait) && [0,1,2,3].all fun z =>
      let y := guess a z
      let j := g.ref i z
      correct a.word a.width z y && (!plausible a y || (decide (j<i) &&
        (g.item j).covers (before a) (a.wait-1) (a.width+1) (y >>> 1)))

theorem extend (h : g.accepts i=true) (s : ∀ j<i, (g.item j).Sound) :
    (g.item i).Sound := by
  simp only [accepts] at h
  split at h
  · simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have m (z : Bool) := h z (by cases z <;> simp)
    exact Block.branch (fun z => g.item (g.ref i z.toNat))
      (fun z => s _ (m z).1) (fun z => (m z).2)
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  apply Block.backward h.1 (fun z => g.item (g.ref i z))
  intro z hz y d
  have k := h.2 z hz
  change plausible (g.item i) (pull _ _ z)=true at d
  have e := uniquePreimage k.1
  dsimp only [y]
  rw [e] at d ⊢
  have b := k.2
  simp only [d,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at b
  exact ⟨s _ b.1,b.2⟩

theorem sound (h : ∀ j : Fin n, g.accepts j.val=true) (q : i<n) :
    (g.item i).Sound := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    exact extend (h ⟨i,q⟩) (fun j l => ih j l (by omega))

end Chart
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
