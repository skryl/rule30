import Rule30.ForwardLoomSkeinStop
import Rule30.ForwardLoomTreadleReturn

/-! A finite raw Treadle stream may hand off to the closed loop.
The stream is supplied in advance. The new loop receives the
actual stored pair from the last window and uses no further input. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open Treadle (Stream Four empty station history)

def program (w : Stream) (m : Nat) : Feed := fun k =>
  if k<29*m then Treadle.feed m w k else loop (k-29*m)
def Loaded (x : Row) (w : Stream) (m : Nat) := Aligned x (program w m) 0 (station empty)
def begin (w : Stream) (m : Nat) := place (supply (program w m) 0) (station empty)

theorem begins (w : Stream) (m : Nat) : Loaded (begin w m) w m := initial _ _ _

theorem complete (w : Stream) (m : Nat) (k : Nat) :
    program w m (29*m+k)=loop k := by
  rw [program,if_neg (by omega),Nat.add_sub_cancel_left]

theorem regular (w : Stream) (m : Nat) : Repeats (program w m) (29*m) 23 := by
  refine ⟨by decide,fun k h => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,complete,complete,cycle.2 _ (Nat.zero_le _)]

theorem installed (w : Stream) (m : Nat) :
    ∃e : Encoding,Loaded (e.row (List.replicate (station empty).val false)) w m := by
  obtain ⟨a,d,q,_,g⟩ := recurring (regular w m)
  refine ⟨install (program w m) a d q,?_⟩
  have z := g (List.replicate (station empty).val false)
  rwa [reads] at z

theorem sameState (w : Stream) (m k : Nat) (l : k≤29*m) :
    state (program w m) 0 (station empty) k=Treadle.label empty w m k := by
  unfold Treadle.label
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,state,ih (by omega),Nat.zero_add,program,if_pos (by omega)]

theorem terminal (w : Stream) (m : Nat) :
    state (program w m) 0 (station empty) (29*m)=station (history empty w m) := by
  rw [sameState _ _ _ (by omega),Treadle.arrive]

theorem thenLoop (w : Stream) (m k : Nat) :
    state (program w m) 0 (station empty) (29*m+k)=state loop 0 (station (history empty w m)) k := by
  induction k with
  | zero => exact terminal w m
  | succ k ih => rw [←Nat.add_assoc,state,ih,state,Nat.zero_add,Nat.zero_add,complete]

variable {x : Row} {w : Stream} {m : Nat}

theorem Loaded.release (g : Loaded x w m) :
    Ready (run x (356323*m)) (station (history empty w m)) := by
  have a := Aligned.after g (29*m)
  rw [terminal,Nat.zero_add,Aligned,Treadle.tails _ loop _ (complete _ _),orbit,
    show period*(29*m)=356323*m by unfold period;omega] at a
  exact a

theorem Loaded.generated (g : Loaded x w (m+4)) :
    let y := run x (356323*(m+4))
    y 7=Braid.Scan.rule110 (w m) (w (m+1)) (w (m+2)) ∧
    (!y 4)=Braid.Scan.rule110 (w (m+1)) (w (m+2)) (w (m+3)) ∧
    Ready (run y stride) (station ((history empty w (m+4)).push (y 7))) := by
  let q := history empty w (m+4)
  have a := g.release.feedback
  have b := g.release
  unfold Ready Aligned at b
  have h : 4<HiddenTile.Holly.width (station q) :=
    (show ∀i : Phase,4<HiddenTile.Holly.width i by decide) _
  have e := (congrArg Bool.not (b.word 4 h).symm).trans (Treadle.entry q).2.1
  exact ⟨a.1,e,a.2⟩

end Rule30.ForwardLoom.Skein
