import Rule30.CompassBellCrestTempoFieldTapSwap

/-! The second pulse is the qualified Queue head. A physical edit
at that pulse suppresses the influence of a third-round data
cell on the stationary alarm. All data cells are unchanged. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap
open Rule30.Rotor.Front.Pair.Compass.Queue
open Flare
open Five.Stock (flip)

def readout (x : Row) (j : Int) (b : Bool) :=
  (rings x ↔ b=true) ∧ ¬rings (flip x (j+2)) ∧
    (rings (flip x (j+3)) ↔ b=false) ∧ ¬rings (flip x (j+1)) ∧
    (rings (flip (flip x (j+1)) (j+2)) ↔ b=true) ∧
    ¬rings (flip (flip x (j+1)) (j+3))

def facts (b : Bool) (v : Nat) :=
  v.testBit 0=false ∧ issue v=(!b) ∧ issue (v ^^^ 4)=true ∧ issue (v ^^^ 8)=b ∧
    issue (v ^^^ 2)=true ∧ issue (v ^^^ 2 ^^^ 4)=(!b) ∧ issue (v ^^^ 2 ^^^ 8)=true

set_option maxHeartbeats 12000000 in
theorem reads (b : Bool) : ∀k : Fin 128,facts b (output (port true b) k.val) := by
  unfold facts
  cases b <;> decide +kernel

variable {x : Row} {n v : Nat} {h e p : Bool}

theorem Last.edit (g : Last x n v) (l : v<128) (a : v.testBit 0=false)
    (k : Nat) (u : k=1 ∨ k=2 ∨ k=3) :
    Last (flip x (Key.tap n+↑k)) n (v ^^^ 2^k) ∧ (v ^^^ 2^k)<128 ∧
      (v ^^^ 2^k).testBit 0=false := by
  refine ⟨⟨g.1.alter (by unfold place;omega),change g.2 k⟩,?_⟩
  have f : ∀v : Fin 128,v.val.testBit 0=false → ∀i : Fin 3,
      (v.val ^^^ 2^(i.val+1))<128 ∧ (v.val ^^^ 2^(i.val+1)).testBit 0=false :=
    by decide +kernel
  rcases u with rfl|rfl|rfl
  · exact f ⟨_,l⟩ a 0
  · exact f ⟨_,l⟩ a 1
  exact f ⟨_,l⟩ a 2

theorem Last.reports (m : 24≤n) (g : Last x n v) (l : v<128) (a : v.testBit 0=false) :
    rings x ↔ issue v=false := by
  obtain ⟨z,r⟩ := g.endAt l a
  rw [Key.exact (beginsAt z (by unfold Key.address Flare.gate;omega)) z,r]

theorem Last.answer (m : 24≤n) (g : Last x n v) (l : v<128) (r : facts h v) :
    readout x (Key.tap n) h := by
  obtain ⟨a,b,c,d,e,f,z⟩ := r
  obtain ⟨g1,l1,a1⟩ := g.edit l a 1 (by decide)
  obtain ⟨g2,l2,a2⟩ := g.edit l a 2 (by decide)
  obtain ⟨g3,l3,a3⟩ := g.edit l a 3 (by decide)
  obtain ⟨g4,l4,a4⟩ := g1.edit l1 a1 2 (by decide)
  obtain ⟨g5,l5,a5⟩ := g1.edit l1 a1 3 (by decide)
  simp only [Int.natCast_one,show (↑(2:Nat):Int)=2 by rfl,show (↑(3:Nat):Int)=3 by rfl,
    show (2:Nat)^1=2 by rfl,show (2:Nat)^2=4 by rfl,show (2:Nat)^3=8 by rfl] at g1 g2 g3 g4 g5 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5
  rw [readout,g.reports m l a,g1.reports m l1 a1,g2.reports m l2 a2,
    g3.reports m l3 a3,g4.reports m l4 a4,g5.reports m l5 a5,b,c,d,e,f,z]
  cases h <;> decide

theorem Active.reading (s : Active x n true h) (m : 24≤n) :
    readout (run x 8) (Key.tap n) h := by
  obtain ⟨k,l,w⟩ := s.ready.update (safe true h).1
  rw [Int.add_sub_cancel] at w
  exact Last.answer m ⟨s.1.next,w⟩ (Nat.mod_lt _ (by decide)) (reads h ⟨k,l⟩)

theorem Route.reading (s : Route x n p e) (m : 24≤n) :
    let j := Key.tap n
    let h := hit p e (x (j+13))
    run x 15 j=h ∧ Rule30.step (flip (run x 15) j)=flip (run x 16) (j+1) ∧
    readout (run x 16) j h := by
  have g := s.launch.2.ready.control
  rw [Int.add_sub_cancel,Bool.true_and,←run_add,←run_add] at g
  have r := s.launch.2.reading m
  rw [←run_add] at r
  exact ⟨g.2.2.1,g.2.2.2,r⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap
