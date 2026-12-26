import Rule30.SuccinctTernaryPrefix

/-!
Composition of all complete records before j, optionally followed by
the partial record that presents the sum. The panels act on the
physical marker left by their predecessors.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

theorem joinPanels {i j k : Fin 5} {u v : List Tile} {m p n q : Nat}
    (a : Trio.Panel (pattern i) (pattern j) (tape u) m p)
    (b : Trio.Panel (pattern j) (pattern k) (tape v) n q) :
    Trio.Panel (pattern i) (pattern k) (tape (u++v)) (m+n) (p+q) := by
  have h : tape (u++v)=(fun s => tape u (tape v s)) := funext (tape_append u v)
  rw [h]
  exact a.follow b

theorem propagation (s : Stream) (j : Nat) :
    Trio.Panel (pattern 2) (pattern (state (incoming s j))) (tape (blocks s j))
      (173282*j) (10212*j) := by
  induction j with
  | zero => exact Trio.Logic.idle _
  | succ j ih =>
    have b := SelectMap.panel (s j) record (state (incoming s j))
    rw [(transition _ _).2.1,sizes.2.2.1,sizes.2.2.2] at b
    rw [Nat.mul_succ,Nat.mul_succ]
    exact joinPanels ih b

theorem addition (s : Stream) (j : Nat) :
    Trio.Panel (pattern 2) (pattern (residue (total (incoming s j) (s j))))
      (tape (partials s j)) (173282*j+89152) (10212*j+5254) := by
  have b := SelectMap.panel (s j) front (state (incoming s j))
  rw [(transition _ _).1,sizes.1,sizes.2.1] at b
  exact joinPanels (propagation s j) b

theorem installed {i : Fin 5} {v : List Tile} {m p : Nat}
    (a : Trio.Panel (pattern 2) (pattern i) (tape v) m p) :
    Mark (steps (SelectMap.seed v) (10+12*p)) (35+m+1) (pattern i) := by
  obtain ⟨h,d⟩ := SelectMap.ready v
  have e := (a.issue (by decide) h d).2
  rw [←steps_add,show 12+12*p=2+(10+12*p) by omega,
    steps_add,←SelectMap.warm,show 36+m=35+m+1 by omega] at e
  exact e

/-- Any required trit of a panel's final marker gives a physical cell
on the whole-line row, without a bound on its unused tail. -/
theorem raw {i : Fin 5} {v : List Tile} {m p t : Nat} {r : Carry} {s : Stream}
    (a : Trio.Panel (pattern 2) (pattern i) (tape v) m p)
    (h : ∀j<36+m,source s j=SelectMap.seed v j) (e : (pattern i)[t]?=some r) :
    let T := 10+12*p+t
    Rule30.run (start s) T (↑T-↑(35+m:Nat))=r.bit := by
  have f := Field.extract (installed a) t e
  rw [←steps_add] at f
  have b := (Machine.Fixed.tickSame h (10+12*p+t) (35+m) (by omega)).trans f
  rw [←RingScan.run_eq] at b
  simpa only [start,atTime,Cascade.frame,Int.zero_add] using b

end Rule30.Succinct.Ternary
