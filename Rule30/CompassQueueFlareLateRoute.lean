import Rule30.CompassQueueFlareLateContact

/-! Compare all operation boundaries in the intact and edited
histories. The tap is also high on empty and all-zero tapes, so
a raw one at tick 98 alone cannot explain the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open ForwardLoom
open ForwardLoom.Switch (Tape)
open Watched.Control.Motion.Vault (Ray.walk)
open Prefix (alarm)

variable (u v : Tape) (w : Word)

def station := ForwardLoom.Toggle.atSite (Switch.front (Feed.distance (u++v).length 483) v)
def indicators (y : Row) (s : Switch.State) :=
  y (station u v+4)=decide (s=.first) ∧ y (station u v+2)=decide (s=.third)

private theorem observed {x : Row} {s : Switch.State} {d : Nat}
    (h : Feed.Ready x d s) :
    indicators u v (run (Feed.board (u++v) 483 d x) (d+78*u.length))
      (u.foldl Switch.act s) := by
  obtain ⟨y,p,e⟩ := Feed.meeting (u++v) 483 h
  obtain ⟨z,q,f⟩ := Switch.process u p
  unfold indicators station
  rw [Feed.board,Toggle.above _ _ _ _ (by
    simp only [Toggle.ray,Feed.deadline,List.length_append,ForwardLoom.Toggle.atSite,Flare.site];omega),
    Toggle.above _ _ _ _ (by
    simp only [Toggle.ray,Feed.deadline,List.length_append,ForwardLoom.Toggle.atSite,Flare.site];omega),
    run_add,e,f,ForwardLoom.Switch.load,ForwardLoom.Switch.fuse,if_neg (by omega),ForwardLoom.Switch.fuse,if_neg (by omega)]
  exact q.tag

theorem observe :
    indicators u v (run (board (u++v) w) (483+78*u.length))
      (u.foldl Switch.act (Feed.state (active w))) :=
  observed u v (ready w)

theorem rerouted :
    indicators u v (run (edited (u++v) w) (385+78*u.length))
      (u.foldl Switch.act (Feed.state (other w))) := by
  rw [edited,board,coord,Feed.edited _ (by omega) (ready w) (by decide : 98≤483)
    _ (by decide)]
  exact observed u v (exchange w)

theorem sameState :
    let i := station u v
    let y := run (edited (u++v) (true::w)) (385+78*u.length)
    let z := run (board (u++v) (false::w)) (483+78*u.length)
    y (i+4)=z (i+4) ∧ y (i+2)=z (i+2) := by
  have a := rerouted u v (true::w)
  have b := observe u v (false::w)
  rw [show active (false::w)=other (true::w) from rfl] at b
  exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

private theorem high : (Ray.walk (upper w) 98).testBit 0=(!other w) := by
  rw [cropped]
  match w with
  | [] => decide +kernel
  | [a] => cases a <;> decide +kernel
  | a::b::s =>
    rw [show (a::b::s).take 2=[a,b] from rfl,
      show other (a::b::s)=b from rfl]
    cases a <;> cases b <;> decide +kernel

theorem at98 : run (board v w) 98 (coord v 165)=(!other w) := by
  have e := (top v w).run 98 0
  rw [Ruler.frame,show coord v 67+↑(0:Nat)+↑(98:Nat)=coord v 165 by unfold coord;omega] at e
  exact e.trans (high w)

theorem shared :
    run (board v []) 98 (coord v 165)=true ∧
    run (board v [false]) 98 (coord v 165)=true ∧
    run (board v [true]) 98 (coord v 165)=true :=
  ⟨at98 v [],at98 v [false],at98 v [true]⟩

def put (x : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else x i

theorem select (b : Bool) :
    alarm.eventually (put (run (board v [true]) 98) (coord v 165) b) ↔
      v.foldl Switch.act (Feed.state b)=.first := by
  cases b
  · have p : put (run (board v [true]) 98) (coord v 165) false=edited v [true] := by
      funext i
      rw [edited,put,Copy.flip]
      split
      · rename_i e
        rw [e,(shared v).2.2];rfl
      rfl
    rw [p,diagnostic]
    rfl
  have p : put (run (board v [true]) 98) (coord v 165) true=run (board v [true]) 98 := by
    funext i
    rw [put]
    split
    · rename_i e
      rw [e,(shared v).2.2]
    rfl
  rw [p,board,Feed.during _ (by omega) (ready _) (by decide : 98≤483)]
  exact Feed.exact v (by omega) ((ready [true]).drop (by decide : 98≤483))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
