import Rule30.CompassBellCrestTempoFieldCarryArcoEffect

/-! The same fixed Coda row and the same unique column trigger. Count from the third header onwards to continue all the generated tag pairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


open Trill (seq tail startTurn hears)

def origin (r : Nat → Row) (u : Nat) := view (r u) 8081
def stamp (j : Nat) := 30*((j+2)/3)+slot ((j+2)%3)

variable {x : Row} {r : Nat → Row} {n u : Nat} {s : Bool} {w : Word}

theorem initialSite (h : Trill.Service r n x) (a : Oak.Last x s) :
    Stable (origin r (Trill.restart n)) s := by
  have g : origin r (Trill.restart n)=Trill.face x 16800 := by
    funext i
    rw [origin,Trill.face,h,view,view,view,
      show (-8697:Int)+(-22+↑(16800:Nat)+i)=8081+i by omega]
    rfl
  rw [g]
  exact steady a _

theorem installed (h : hears (run ((Coda.code 1).row w)) u) :
    Stable (origin (run ((Coda.code 1).row w)) u) (tail w) := by
  rw [(Trill.heard (Trill.inputRun w) u).mp h]
  exact initialSite (Trill.ordinary w) (Trill.starts w)

theorem pairsAt (a : Stable x (tail w)) (j : Nat) :
    Read (run x) (stamp j)
      (Chime.current (seq w) (startTurn w+j)) (Chime.menu (seq w) (startTurn w+j)) := by
  have l : j%3<3 := by omega
  rw [show startTurn w+j=startTurn w+3*(j/3)+j%3 by omega,Trill.menu _ _ l,Trill.values _ _ l]
  have c : first (tail w) ((j+2)%3)=Trill.first (tail w) (j%3) := by
    unfold first Trill.first;split <;> split <;> first | rfl | omega
  have d : second ((j+2)%3)=Trill.second (j%3) := by
    unfold second Trill.second
    congr 1;apply propext;omega
  rw [←c,←d]
  exact natural a _ (by omega)

theorem exact (a : Stable x s) (t : Nat) :
    15≤t ∧ seen (run x) t ↔ ∃j,t=stamp j := by
  constructor
  · rintro ⟨l,p⟩
    let k := t/30
    have b : t=30*k+t%30 := by unfold k;omega
    rw [b,starts (ready a) _ (by omega)] at p
    rcases p with p|p|p
    · exact ⟨3*k-2,by unfold stamp slot;split <;> omega⟩
    · exact ⟨3*k-1,by unfold stamp slot;split <;> first | omega | split <;> omega⟩
    · exact ⟨3*k,by unfold stamp slot;split <;> first | omega | split <;> omega⟩
  rintro ⟨j,rfl⟩
  refine ⟨?_,(natural a ((j+2)/3) (show (j+2)%3<3 by omega)).1⟩
  unfold stamp slot
  split <;> first | omega | split <;> omega

theorem atSite (x : Row) (u t : Nat) (i : Int) :
    point (run (origin (run x) u)) t i=
      run x (u+t) (8081+((guide (run (origin (run x) u)) t).site+i)) := by
  rw [point,view,origin,Fir.view_run,view,←run_add]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
