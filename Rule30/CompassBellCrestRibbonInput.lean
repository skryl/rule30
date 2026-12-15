import Rule30.CompassBellCrestRibbonImmediate

/-!
The generic guard can wait with either matched pair. On these
installed boards all preceding waits actually present the low pair.
Thus the last cell of the five-site detector alone reads the current
phase-one head at each live comparison, directly and without negation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Port (Rest Call Ready)
open Queue.Flare.Relay (target atStep)
open Relay (Before earlier anchor capAt interval)

variable {w : Word} {i k j : Nat}

theorem intact (f : Fault (layout w) i) (e : j≤26*i) :
    Rest (run (code.row w) (11*j)) 9 := by
  have h := called f
  have a := (interval i).1
  match j with
  | 0 => exact port w
  | 1 =>
    rw [encoded]
    apply Queue.Flare.Port.restOfBase
    intro z l
    have b := (h.armed.rearmed h.result.1).1
    change run (board w) 11 z=_
    rw [b _ (by omega)]
    exact same (by omega)
  | j+2 =>
    rw [encoded]
    apply Queue.Flare.Port.restOfBase
    intro z l
    have b := ((h.armed.start (h.onset (discrepancy f))).run (11*j)).1
    rw [←run_add,show 11*2+11*j=11*(j+2) by omega] at b
    unfold center Queue.Flare.phase at b
    rw [b _ (by omega)]
    exact same (by omega)

theorem pristine (e : Clean (layout w)) (j : Nat) :
    Rest (run (code.row w) (11*j)) 9 := by
  rw [encoded]
  have a : Signed w := shielded w e
  have b := (a.band (11*j)).1
  have d := (interval (size w)).2
  apply Queue.Flare.Port.restOfBase
  intro z l
  rw [b _ (by omega)]
  exact same (by omega)

theorem incoming (f : Fault (layout w) i) :
    Call (run (code.row w) (11*(1+26*i))) 9 := by
  have p : first (code.row w) (40+286*i) := by rw [encoded];exact fired f
  obtain ⟨j,h,d⟩ := (Queue.Flare.Port.time (port w).ready _).mp p
  have g := Queue.Flare.Port.before (port w).ready h.2
  rw [show 1+26*i=j by unfold flightTime at d;omega]
  rcases g with g|g
  · have r := g.matching
    have q := h.1
    rw [q.1,q.2] at r;contradiction
  exact g

theorem input (e : Before w (3*k+1)) :
    let x := snapshot w (3*k+1)
    (Rest x 9 ∧ ¬target.marked (atStep w (3*k+1))) ∨
    (Call x 9 ∧ target.marked (atStep w (3*k+1))) := by
  dsimp only [snapshot]
  rw [show clock (3*k+1)=11*(1+26*k) by unfold clock;omega]
  rcases all w with ⟨h,y⟩|⟨i,m,f⟩
  · exact .inl ⟨pristine y _,h _⟩
  have d := earlier e m
  by_cases p : k=i
  · subst k;exact .inr ⟨incoming f,m.2⟩
  exact .inl ⟨intact f (by omega),(m.1 _ (by omega)).2⟩

theorem literalHead (e : Before w (3*k+1)) :
    let x := snapshot w (3*k+1)
    x 16=false ∧ x 17=(atStep w (3*k+1)).tape.head?.getD false := by
  have g := head e
  have h := (checked e).2.2
  dsimp only
  rcases input e with ⟨b,u⟩|⟨b,u⟩
  · have z := b.2
    change Center.Reverse.word (snapshot w (3*k+1)) 9 9=120 at z
    have q : run (code.row w) (Relay.listen k) 12=true := by rw [←Bool.not_eq_false];exact mt h.mp u
    rw [g,q]
    have a := Center.word_bit (snapshot w (3*k+1)) 9 (show 7<9 by decide)
    have d := Center.word_bit (snapshot w (3*k+1)) 9 (show 8<9 by decide)
    rw [z] at a d
    exact ⟨a.symm,d.symm⟩
  rw [g,h.mpr u]
  exact b.pair

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
