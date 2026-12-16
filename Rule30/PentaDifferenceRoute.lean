import Rule30.PentaDifferenceQuiet

/-! The first mismatch emerges from each earlier matching pair in
850 ticks. Only the segment ending at that mismatch is used in the
proof. Its eastern continuation may be arbitrary data. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
set_option Elab.async false

def road (s : Stream) : Nat → List Piece
  | 0 => []
  | i+1 => idleStage (s i).1 ++ road s i

def pathTo (s : Stream) (i : Nat) := spacer ++ road s i
def delay (i : Nat) := 578+850*i
def turns (i : Nat) := 68+85*i
def arrival (i : Nat) := 5202+6630*i

theorem spanRoad (s : Stream) (i : Nat) :
    Pace.width (road s i)=984*i ∧ ticks (road s i)=850*i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [road,width_append,ticks_append]
    have d := sizeStage (s i).1
    omega

theorem pathFacts (s : Stream) (i : Nat) :
    gate i-↑(Pace.width (pathTo s i))=90 ∧ 153+ticks (pathTo s i)=delay i ∧
    Pace.offset (pathTo s i)%17=0 := by
  have h := spanRoad s i
  have l := complete (pathTo s i)
  have t : ticks (pathTo s i)=425+850*i := by
    rw [pathTo,ticks_append,h.2,show ticks spacer=425 by decide]
  rw [pathTo,width_append,show Pace.width spacer=492 by decide]
  unfold delay gate edge
  change _ ∧ 153+ticks (pathTo s i)=_ ∧ Pace.offset (pathTo s i)%17=0
  omega

theorem schedule (i : Nat) :
    delay i+68*turns i=arrival i ∧ (90:Int)-10*↑(turns i)+↑(delay i)= -12 ∧
    delay i%17=0 ∧ arrival i%442=340 := by
  unfold delay turns arrival
  omega

variable {s : Stream} {i : Nat}

theorem ready (m : Nat) (e : ∀ j<i,diff (s j)=false) :
    Cold (row s) (edge i) 0 (road s i ++ track m) := by
  induction i with
  | zero => exact idleFloor _ _
  | succ i ih =>
    have g := sizeStage (s i).1
    rw [road,List.append_assoc]
    exact concatCold (start _ _ (e i (by omega))) (ih (fun _ z => e _ (by omega)))
      (by unfold edge;omega) g.2.2

theorem First.ready (e : First s i) (m : Nat) :
    Cold (row s) (gate i) 0 (pathTo s i ++ track m) := by
  rw [pathTo,List.append_assoc]
  exact concatCold (filler s i) (Difference.ready m e.2)
    (by rw [show Pace.width spacer=492 by decide];unfold gate;omega) (by decide)

theorem First.launch (e : First s i) (m : Nat) :
    Hot (Ruler.frame (row s) 153) (gate i) (pathTo s i ++ track m) :=
  (signal (plate _ _) e.1 (e.ready m)).1

theorem First.travel (e : First s i) (m : Nat) :
    Hot (Ruler.frame (row s) (delay i)) 90 (track m) := by
  have g := (e.launch m).travel
  have d := pathFacts s i
  rwa [←Ruler.add,d.1,d.2.1] at g

theorem First.early (e : First s i) {t : Nat} (l : t<delay i) (m : Nat) :
    Cold (Ruler.frame (row s) t) 90 t (track m) := by
  have d := pathFacts s i
  by_cases a : t≤153
  · have g := ((signal (plate _ _) e.1 (e.ready m)).2 t a).endOf
    rw [d.1] at g
    exact g.phase_eq (by omega)
  obtain ⟨j,p,r,c,v,_,q⟩ := (e.launch m).slice (t-153) (by omega)
  rw [←Ruler.add,show 153+(t-153)=t by omega] at c
  have g := c.endOf
  rw [v,d.1] at g
  exact g.phase_eq (by omega)

end Rule30.Penta.Slant.Difference
