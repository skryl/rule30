import Rule30.BobbinOrbitField

/-!
At contact the two initial rows differ only at site 2571. A one
there selects the stop word. Every live turn and every complete
turn of the stopping branch displays its own active block.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Ivy.Fifo (Word line)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 240000

def row (b : Bool) := Tag.start (!b)
def stamp (k : Nat) := period*k
def read (z : Row) (k : Nat) := glyph (run z (stamp k+301))
def issue (z : Row) (k : Nat) := printout (run z (stamp k+305))
def first (z : Row) : Word := [z 2559,z 2560,z 2564,z 2565,z 2571]

theorem common (j : Int) : row false j≠row true j ↔ j=2571 :=
  Tag.oneCell Tag.baseReady j

theorem input (b : Bool) : row b 2571=b ∧ first (row b)=switch b := by
  have t : row b 2571=b := (Tag.input Tag.baseReady (!b)).trans (Bool.not_not b)
  have z : first (row false)=X := by
    have a := Tag.baseReady.round.ring
    have w (j : Nat) (l : j<29) :
        row false (2550+↑j)=(shell (Ring.code (items 0))).testBit j :=
      by
      have h := (a.word j (by
        have : 29≤HiddenTile.Holly.Home.Four.span (Ring.code (items 0)) := by decide
        omega)).symm
      rw [Int.zero_add] at h
      exact h
    unfold first
    rw [show (2559:Int)=2550+↑(9:Nat) by decide,w _ (by decide),
      show (2560:Int)=2550+↑(10:Nat) by decide,w _ (by decide),
      show (2564:Int)=2550+↑(14:Nat) by decide,w _ (by decide),
      show (2565:Int)=2550+↑(15:Nat) by decide,w _ (by decide),
      show row false 2571=false from Tag.input Tag.baseReady true]
    rfl
  refine ⟨t,?_⟩
  cases b
  · exact z
  have a (j : Int) (h : j≠2571) : row true j=row false j :=
    Eq.symm (Decidable.byContradiction fun e => h ((common j).mp e))
  unfold first at z ⊢
  rw [a 2559 (by decide),a 2560 (by decide),a 2564 (by decide),a 2565 (by decide),t]
  simp only [X,List.cons.injEq] at z
  rw [z.1,z.2.1,z.2.2.1,z.2.2.2.1]
  rfl

theorem fixed : ∃e : Encoding,∀b,e.row (Tag.seed (!b))=row b := by
  obtain ⟨e,g⟩ := Tag.fixed
  exact ⟨e,fun b => g (!b)⟩

theorem shift (k : Nat) : run (row false) (stamp k)=run (orbit Tag.base k) 64012 := by
  change run (run Tag.base 64012) (stamp k)=_
  rw [orbit,←run_add,←run_add,Nat.add_comm]
  rfl

theorem stationary (k : Nat) :
    read (row false) k=active (state (maps repeatN) 0 0 k) ∧
    issue (row false) k=emitted (state (maps repeatN) 0 0 k) := by
  have a := display (Tag.baseReady.after k).round
  rw [←shift] at a
  rw [read,issue,run_add,run_add (row false) (stamp k) 305]
  exact a

theorem returning (k : Nat) : read (row false) k=letter k ∧
    (issue (row false) k=Y ↔ k%3=2) := by
  obtain ⟨a,b⟩ := stationary k
  rw [a,b,letter]
  obtain ⟨e,f,g⟩ := Station.cycle 0 (k/3)
  rcases (show k=3*(k/3) ∨ k=3*(k/3)+1 ∨ k=3*(k/3)+2 by omega) with u|u|u
  · rw [←u] at e
    rw [e,if_pos (by omega),iff_false_intro (by omega : k%3≠2)]
    decide
  · rw [←u] at f
    rw [f,if_neg (by omega),if_pos (by omega),iff_false_intro (by omega : k%3≠2)]
    decide
  rw [←u] at g
  rw [g,if_neg (by omega),if_neg (by omega),iff_true_intro (by omega : k%3=2)]
  decide

theorem stopping : read (row true) 0=H ∧
    read (row true) 1=P ∧ ∀ k,read (row true) (k+2)=O := by
  have a := alternate Tag.baseReady.round
  have b : Ready (run (row true) 5525) repeatN 1 2 := Tag.returnTo Tag.baseReady false
  have f (k : Nat) : read (row true) (k+1)=active (state (maps repeatN) 1 2 k) := by
    have h := (display (b.after k).round).1
    rw [orbit,←run_add,←run_add,←run_add] at h
    rw [read,show stamp (k+1)+301=5525+(period*k+(64012+301)) by unfold stamp period;omega]
    exact h
  refine ⟨a.1,f 0,?_⟩
  intro k
  rw [show k+2=k+1+1 by omega,f,lastOne]
  rfl

theorem alarm (b : Bool) (t : Nat) :
    detector.fires (run (row b) t) ↔ b=true ∧ ∃r,t=76027+period*r := by
  cases b
  · exact iff_of_false (Tag.live Tag.baseReady t).2.2 (by simp)
  rw [and_iff_right rfl]
  exact (Tag.halted Tag.baseReady t).2

theorem physical (b : Bool) :
    (∃ t,line source (seed 0 b) t=[]) ↔ detector.eventually (row b) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨76027,(alarm _ _).mpr ⟨((decision _ _ _).mp h).1,0,rfl⟩⟩
  rintro ⟨t,h⟩
  exact ⟨_,(decision _ _ _).mpr ⟨((alarm b t).mp h).1,Nat.le_refl _⟩⟩

end Rule30.ForwardLoom.Bobbin.Orbit
