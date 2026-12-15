import Rule30.HiddenTileTwigParity

/-! A concrete trajectory repeatedly generates two occupied
heads and one empty launch. Either positive contact has a
nonvanishing influence arbitrarily far along this trajectory. -/
namespace Rule30.HiddenTile.Twig
open Willow (pair older)
open Birch (At)
open Spruce (reader)

theorem pattern (n k : Nat) :
    older (state rhythm n (pair true false) k)=decide (k%3≠2) := by
  rw [reduced]
  have l : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases l with h|h|h <;> rw [h] <;>
    simp only [state,rhythm,compile,xorRules,step,Willow.pair.left,Willow.pair.right] <;> decide

def Reach (x : Row) :=
  (∀k,Raw (window x k) (decide (k%3≠2))) ∧
  ∀k,k%3≠2 →
    At reader (window x k) 0 0 [] 0 29 ∧
    At reader (window x k) 49 3 [] 98 122 ∧
    ∀d j,Strike d j → ∀u,
      (symbol x (k+1+u) ^^ Cedar.result (editedWindow x k d j (k+1+u)))=decide (u%3≠1)

theorem Aligned.reach {x : Row} {n : Nat} (g : Aligned x (supply rhythm) n (pair true false)) :
    Reach x := by
  have w (k : Nat) := (g.command (unlimited rhythm n (k+1))).1
  constructor
  · intro k
    rw [←pattern n k]
    exact raw (w k)
  intro k l
  have e := (g.command (unlimited rhythm n (k+1))).2.2.2.mpr
    ((pattern n k).trans (decide_eq_true l))
  have c := g.contacts (unlimited rhythm n (k+1)) e
  exact ⟨c.1,c.2.1,fun _ _ => g.influence e⟩

theorem exampleRun :
    ∃e : Encoding,(∀w,Aligned (e.row w) (supply rhythm) 0 (input w)) ∧
      Reach (e.row [true,false]) := by
  obtain ⟨a,d,l,_,g⟩ := recurring rhythm.fixed
  exact ⟨install rhythm a d l,g,(g [true,false]).reach⟩

end Rule30.HiddenTile.Twig
