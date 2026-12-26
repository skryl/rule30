import Rule30.SuccinctWestCubeCounterTriplePhase

/-! On the increment branch only two sites of the remaining cone
depend on either input. They independently control the second break,
the write and the register. The hypothesis below is on a single row.
Nothing in the execution changes that row after it is supplied. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
open Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep
set_option Elab.async false
set_option maxHeartbeats 4400000
attribute [local irreducible] Rule30.run

variable {x y : Row} {q c r z : Bool}

theorem clean (h : Ready x (-90957) true q c) (g : Ready y (-90957) true r z) (i : Int)
    (l : -37727<i) (e : i≠ -37715) : run x 53230 i=run y 53230 i := by
  by_cases a : -37715<i
  · exact light_cone fun j u _ => outside (packet h) (packet g) j (by omega)
  let j := (i+37727).toNat
  have b : j<12 := by unfold j;omega
  rw [show i= -37727+↑j by unfold j;omega,support h _ b,support g _ b,
    if_neg (show j≠0 by unfold j;omega),if_neg (show j≠0 by unfold j;omega)]

def Wired (y : Row) :=
  ∀i : Int, -37727<i → i≠ -37715 → y i=run (board 0 true false false) 53230 i

theorem feeds (h : Ready x (-90957) true q c) : Wired (run x 53230) :=
  clean h (start 0 true false false)

theorem matchCone (h : Wired y) (g : Ready x (-90957) true (y (-37715)) (!y (-37727)))
    (t : Nat) (i : Int) (l : -37727+↑t≤i) : run y t i=run x (53230+t) i := by
  rw [run_add]
  apply light_cone
  intro j a _
  by_cases u : j= -37727
  · subst j
    have z := support g 0 (by decide)
    simp only [Int.natCast_zero,Int.add_zero,if_true,Bool.not_not] at z
    exact z.symm
  by_cases v : j= -37715
  · subst j
    exact (congrArg Prod.fst (beats g).2.2).symm
  exact (h j (by omega) v).trans (feeds g j (by omega) v).symm

theorem control (h : Wired y) :
    run y 37726 (-1)=(!y (-37727)) ∧
    (∀i : Nat,i<5 → run y 37726 ↑i=y (-37715)) ∧
    run y 37727 0=(!y (-37727) ^^ y (-37715)) ∧
    Register (run y 495634) 457919 true (y (-37715)) (add 0 (y (-37715)).toNat) := by
  have g := start 0 true (y (-37715)) (!y (-37727))
  have a := arrive g
  rw [Nat.mul_zero,Rule30.run] at a
  have v : ∀q,amount true q=q.toNat := by decide
  refine ⟨(matchCone h a _ _ (by omega)).trans (contact a).1,
    fun i l => (matchCone h a _ _ (by omega)).trans ?_,
    (matchCone h a _ _ (by omega)).trans ?_,?_⟩
  · rw [show 53230+37726=90956 by decide,copies a i l,Bool.true_and]
  · rw [show 53230+37727=90957 by decide,write a,Bool.true_and]
  have w := step (packet a)
  rw [v] at w
  apply same w
  intro i l
  exact matchCone h a 495634 i (by omega)

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
