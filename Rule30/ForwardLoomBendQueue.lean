import Rule30.ForwardLoomBendRefresh
import Rule30.HiddenTileIvyDelay

/-! A received packet starts the four-tape cyclic tag machine.
In the reserve family the old one is held independently while the
incoming bit chooses whether to add another one. Each subsequent
raw head sample decides the next real append on this same orbit. -/
namespace Rule30.ForwardLoom.Bend.Intake
open HiddenTile
open HiddenTile.Ivy (period)
open HiddenTile.Ivy.Fifo (feed tape Fits table)
open HiddenTile.Willow (pair)
open HiddenTile.Twig (state)
open CTS (Program)

def queued (x : Row) (u k : Nat) :=
  tape (pair (run x (u+period*k) 16860) (run x (u+period*k) 16863))
def Loaded (x : Row) (u : Nat) (p : Program) (w : List Bool) :=
  Starts x u (feed p) (Twig.input w)

variable {x : Row} {u m n : Nat} {p : Program} {w : List Bool}

theorem Loaded.all (g : Loaded x u p w) (h : Fits p w) (k : Nat) :
    queued x u k=Ivy.Fifo.line p w k := by
  rw [queued,stored g,Ivy.Fifo.stateAt h,h k]

theorem Loaded.action (g : Loaded x u p w) (h : Fits p w) (k : Nat) :
    queued x u (k+1)=(queued x u k).tail ++
      (if run x (u+(period*k+16075)) 1733 then table p k else []) := by
  have e : Ivy.Fifo.Loaded (run x u) p w := g.1
  have a := e.action h k
  simp only [Ivy.Fifo.read,Ivy.Fifo.packet,←run_add] at a
  exact a

theorem Loaded.report (g : Loaded x u p w) (h : Fits p w) (t : Nat) :
    listen (run x) t ↔ ∃k,t=u+period*k+24616 ∧ Ivy.Fifo.line p w k=[] := by
  rw [Starts.exactly g]
  apply exists_congr
  intro k
  rw [Ivy.Fifo.stateAt h,(h k).empty]

theorem Loaded.halts (g : Loaded x u p w) (h : Fits p w) :
    (∃t,listen (run x) t) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨k,_,e⟩ := (g.report h _).mp a
    exact ⟨k,e⟩
  rintro ⟨k,e⟩
  exact ⟨_,(g.report h _).mpr ⟨k,rfl,e⟩⟩

theorem loaded (n : Nat) (q b : Bool) (p : Program) :
    Loaded (board n q b (feed p)) (setup n) p (tape (pair q b)) := by
  rw [Loaded,Ivy.Fifo.tape.round]
  exact start n q b _

namespace Reserve
open HiddenTile.Ivy.Fifo.Reserve (shortUnary dies fullStep program)


def runWith (n m : Nat) (b : Bool) := board n true b (feed (program m))

theorem clear (g : Starts x u (feed (program m)) (pair true true)) :
    Ivy.Cyclic (run x) u (period*(m+2)) ∧ ∀t,¬listen (run x) t := by
  have l : Ivy.Fifo.Loaded (run x u) (program m) [true,true] := g.1
  refine ⟨?_,fun t h => ?_⟩
  · intro t a
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    have e := (Ivy.Fifo.Reserve.unchanged l).1 k (Nat.zero_le _)
    rwa [←run_add,← run_add,←Nat.add_assoc] at e
  obtain ⟨k,_,e⟩ := (g.exactly t).mp h
  exact fullStep m k e

theorem expire (g : Starts x u (feed (program m)) (pair true false)) (t : Nat) :
    listen (run x) t ↔ ∃k,t=u+period*k+24616 ∧ m+1≤k := by
  have h : Loaded x u (program m) [true] := g
  rw [h.report (shortUnary m).fits]
  apply exists_congr
  intro k
  rw [dies m k]

theorem answer {b : Bool} (g : Starts x u (feed (program m)) (pair true b)) (t : Nat) :
    listen (run x) t ↔ b=false ∧ ∃k,t=u+period*k+24616 ∧ m+1≤k := by
  cases b
  · exact (expire g t).trans (and_iff_right rfl).symm
  exact iff_of_false ((clear g).2 t) (fun h => by cases h.1)

theorem both (n m : Nat) :
    (∀j,runWith n m false j≠runWith n m true j ↔ j=16876+sender n+11) ∧
    Ivy.Cyclic (run (runWith n m true)) (setup n) (period*(m+2)) ∧
    ∀b t,listen (run (runWith n m b)) t ↔
      b=false ∧ ∃k,t=setup n+period*k+24616 ∧ m+1≤k := by
  refine ⟨?_,(clear (start n true true _)).1,fun b => answer (start n true b _)⟩
  intro j
  rw [runWith,runWith,board,board,Intake.line,Intake.line,Fir.view,Fir.view,switch]
  omega

theorem causal (n m : Nat) (b v : Bool) :
    let z := replace (run (install n true b (Ivy.supply (feed (program m)) 0)) (date n+16)) true v
    run z 4 (-4)=v ∧ ∀t,listen (run (aim z)) t ↔
      v=false ∧ ∃k,t=11+period*k+24616 ∧ m+1≤k := by
  dsimp only
  rw [run_add]
  obtain ⟨a,h⟩ := (launch n true b (Ivy.supply (feed (program m)) 0)).replay true v
  exact ⟨a,answer h⟩

end Reserve
end Rule30.ForwardLoom.Bend.Intake
