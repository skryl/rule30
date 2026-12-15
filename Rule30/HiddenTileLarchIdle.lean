import Rule30.HiddenTileLarchFrame

/-! Remove the sender and continue the field to the east.
Precisely the same receiver now completes a miss on every
revolution forever. -/
namespace Rule30.HiddenTile.Larch
open Rotor.Front.Pair.Compass (stock bit)
open Ruler (frame)
open Fir (view)

def idle (w : Nat) : Row := fun i => if i< -1 then board w 0 false i else stock 84 i

variable {w : Nat} {i : Int}

theorem idle.east (w t : Nat) (i : Int) (l : -1≤i) :
    frame (idle w) t i=base t i := by
  have a : ∀i≥ -1,idle w i=stock 84 i := fun _ h => if_neg (by omega)
  exact (Ruler.same a t i l).trans
    (congrFun (Rotor.Front.Pair.Compass.DoubleTape.phase _ _) i)

theorem idle.west (w : Nat) (h : 1≤w) (l : i< -↑w) : idle w i=false := by
  rw [idle];split
  · rw [board,Encoding.row,if_pos (by change i< -↑w;exact l)]
    simp [code,Period.read]
  omega

theorem idle.same (l : 2≤w) (k : Nat) (b : Bool) (i : Int) (u : i≤0) :
    board w k b i=idle w i := by
  by_cases h : i< -1
  · rw [idle,if_pos h]
    exact shared l k 0 b false i u
  have z := (fixed l k b).before 0 (by omega) i (by omega) u
  rw [Ruler.origin] at z
  rw [z,idle,if_neg h]
  rfl

theorem idle.agree (l : 2≤w) (t : Nat) (h : t≤12965) :
    ∀i≤0,frame (idle w) t i=frame (board w 0 false) t i := by
  induction t with
  | zero =>
    intro i p
    rw [Ruler.origin,Ruler.origin]
    exact (idle.same l _ _ _ p).symm
  | succ t ih =>
    intro i p
    by_cases a : i< -1
    · rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,
        ih (by omega) _ p,ih (by omega) _ (by omega),ih (by omega) _ (by omega)]
    exact (idle.east _ _ _ (by omega)).trans ((fixed l 0 false).before _ h _ (by omega) p).symm

theorem idle.ready (l : 2≤w) : frame (idle w) 12965=watch (frame (board w 0 false) 12965) := by
  funext i
  rw [watch]
  split
  · exact idle.agree l _ (by omega) _ (by omega)
  rw [idle.east _ _ _ (by omega),←Nat.add_zero 12965,base.next]
  rfl

theorem forever (l : size≤w) (d : Nat) :
    Test (aperture (run (idle w)) w d) false ∧ ¬arrival (run (idle w)) d := by
  have a : 2≤w := by unfold size at l;omega
  have z := ((fixed a 0 false).after.quiet l d)
  rw [←idle.ready a,read,←Ruler.add] at z
  have e : aperture (run (idle w)) w d=frame (idle w) (date w d) := by
    funext i
    rw [aperture,view,frame,Int.add_comm]
  rw [e]
  refine ⟨z,fun f => f.1 ?_⟩
  have p := idle.east w d (-1) (by omega)
  rwa [frame,show (-1:Int)+↑d=↑d-1 by omega] at p

end Rule30.HiddenTile.Larch
