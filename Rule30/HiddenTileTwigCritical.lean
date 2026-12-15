import Rule30.HiddenTileTwigFeedback

/-! For 3n+2 raw turns the stationary clock breaks. Every one of
the 2n+2 real positive heads is necessary. Vetoing either contact
of any one of them preserves the period-101 clock forever. -/
namespace Rule30.HiddenTile.Twig
open Willow (older pair)
open Birch (At)
open Spruce (reader)

def exampleBoard (N : Nat) := board rhythm N (pair true false) older
def ends (N : Nat) := N%3=1

variable {N k d j : Nat}

theorem trace (h : k≤N) :
    Raw (launch (exampleBoard N) N k) (decide (k%3≠2)) := by
  rw [←pattern 0 k]
  exact uniform h _ _

theorem success (h : k≤N) :
    Cedar.occupied (launch (exampleBoard N) N k) ↔ k%3≠2 :=
  (trace h).2.2.2.2.trans (by simp)

theorem positive (h : k≤N) (a : k%3≠2) :
    let y := launch (exampleBoard N) N k
    At reader y 0 0 [] 0 29 ∧ At reader y 49 3 [] 98 122 ∧
      run (Mast.flip y 29) 98 122=false ∧ ¬reader.Mark 2 1 (Ruler.frame (Mast.flip y 29) 98) := by
  have z := (trace h).1
  rw [decide_eq_true a] at z
  exact ⟨z.writerSite,z.childSite,z.vetoBit,z.veto⟩

theorem ordinaryClock (N : Nat) : Recorded (run (exampleBoard N)) N (decide (N%3≠2)) := by
  rw [←pattern 0 N]
  exact measured ..

theorem required (h : k≤N) (e : ends N) (a : k%3≠2) (s : Strike d j) :
    Recorded (editBoard (exampleBoard N) N k d j) N false := by
  have u := (success h).mpr a
  rcases Nat.lt_or_eq_of_le h with l|rfl
  · obtain ⟨m,eN⟩ := Nat.exists_eq_add_of_le (show k+1≤N by omega)
    subst N
    unfold ends at e
    have c := difference (pair true false) k m ((pattern 0 k).trans (decide_eq_true a))
    rw [pattern,decide_eq_true (by omega),decide_eq_true (by omega)] at c
    have z : older (modified rhythm (pair true false) k m)=false := by
      cases q : older (modified rhythm (pair true false) k m) <;> simp [q] at c ⊢
    rw [←z]
    rw [exampleBoard,atLaunch,original] at u
    exact intervention u s
  exact terminalVeto u s

theorem critical (n : Nat) :
    let N := 3*n+1
    let x := exampleBoard N
    Recorded (run x) N true ∧
    (∀k,k≤N → (Cedar.occupied (launch x N k) ↔ k%3≠2)) ∧
    ∀k,k≤N → Cedar.occupied (launch x N k) →
      Recorded (editBoard x N k 0 697) N false ∧
      Recorded (editBoard x N k 98 790) N false := by
  dsimp only
  refine ⟨?_,fun _ l => success l,fun k l a => ?_⟩
  · have p := ordinaryClock (3*n+1)
    rwa [decide_eq_true (by omega)] at p
  have v := (success l).mp a
  have e : ends (3*n+1) := by unfold ends;omega
  exact ⟨required l e v (Or.inl ⟨rfl,rfl⟩),required l e v (Or.inr ⟨rfl,rfl⟩)⟩

end Rule30.HiddenTile.Twig
