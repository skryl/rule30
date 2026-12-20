import Rule30.GridRevisitPhaseDelayRead
import Rule30.GridRevisitPhaseDelayArray

/-!
A dormant board, including the entire independent table and both
infinite input tapes, returns after 34 ticks up to a translation by
34. This uses no assumption about a finite bound on the tapes.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
open HiddenFollow
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Fir (view view_run)
open Ruler (frame)
open Unary (Program Ahead)
open Pair (Bits Initial)

variable {x y : Row} {j : Int} {p n q : Nat} {v : Program} {f g : Bits}

private theorem same (a : Strip x j n q) (b : Strip y j n q) (i : Int)
    (l : j≤i) (r : i<j+↑n) : x i=y i := by
  rw [show i=j+↑((i-j).toNat) by omega,a _ (by omega),b _ (by omega)]

private theorem upper {u : List Bool} (a : Cold x j p u) (b : Cold y j p u)
    (i : Int) (l : j-↑(distance u)≤i) (r : i<j) : x i=y i := by
  induction u generalizing j p with
  | nil => rw [distance] at l;omega
  | cons c u ih =>
    rw [Cold] at a b
    rw [distance] at l
    by_cases t : j-↑(span c)≤i
    · exact same a.1 b.1 i t (by omega)
    exact ih a.2 b.2 (by omega) (by omega)

private theorem lower (a : Ahead x 0 p v) (b : Ahead y 0 p v)
    (i : Int) (l : i<0) : x i=y i := by
  by_cases t : -1194≤i
  · exact same a.1 b.1 i (by omega) (by omega)
  let k := (-1195-i).toNat/4983
  have e : -6177-4983*(k:Int)≤i ∧ i< -1194-4983*(k:Int) := by unfold k;omega
  by_cases h : -4983-4983*(k:Int)≤i
  · exact same (a.2 k).1 (b.2 k).1 i (by omega) (by omega)
  exact same (a.2 k).2 (b.2 k).2 i (by omega) (by omega)

theorem miss (h : ∀i,(f i && g i)=false) (i : Nat) :
    (space f i && space g i)=false := by
  rw [space,space]
  split
  · exact h _
  rfl

theorem period (h : ∀i,(f i && g i)=false) (v : Program) (n : Nat) :
    frame (row f g v) (34*n)=row f g v := by
  funext i
  by_cases l : i<0
  · have u := quiet h v
    exact lower ((u.1.wait (t:=34*n) (fun k _ => u.2 k)).rephase (by omega : _=18%34))
      u.1 i l
  have r := Pair.Converter.absent 15423 (west v) (space f) (space g) (miss h)
  by_cases z : i<15423
  · have u := ready f g v
    exact upper ((u.wait (t:=34*n) (fun k _ => r k)).rephase (by omega : _=22%34))
      u i (by rw [alignment.1];omega) z
  let u := Pair.installed (space f) (space g) (fun _ => false)
  by_cases m : i<16187
  · have q := Pair.Converter.body 15423 (west v) (space f) (space g)
    have e := Pair.Converter.wait 15423 (west v) (space f) (space g) (u.quiet (miss h) (34*n))
    have t := Pair.Converter.prepare q e
    rw [Pair.Converter.level,show (17+34*n)%34=(17+0)%34 by omega] at t
    exact same t q i (by omega) (by omega)
  let k := (i-16187).toNat/390
  have d := u.idle (miss h) (34*n) k
  rw [(Pair.passive (miss h k)).1.reduce,show 34*n%17=0 by omega,Pair.layer] at d
  have e := same d (u.2 k) (i-16171) (by unfold Pair.home k;omega)
    (by unfold Pair.home k;omega)
  have b := Pair.Converter.front 15423 (west v) (space f) (space g) (34*n) (i-16187).toNat
  rw [show (15423:Int)+764+↑(i-16187).toNat=i by omega,
    show (16:Int)+↑(i-16187).toNat=i-16171 by omega] at b
  rw [row,b,e,Pair.Converter.install,if_neg z,if_neg (by omega)]
  rfl

theorem idle_board (h : ∀i,(f i && g i)=false) (v : Program) (n : Nat) :
    frame (board f g v) (34*n)=board f g v := by
  have e := congrArg (fun x => run x 2) (period h v n)
  have u : frame (row f g v) (34*n)=view (run (row f g v) (34*n)) (34*n:Nat) := by
    funext i
    rw [frame,view,Int.add_comm]
  rw [u] at e
  dsimp only at e
  rw [view_run,←run_add,Nat.add_comm (34*n) 2,run_add] at e
  funext i
  have q := congrFun e i
  rw [view,Int.add_comm] at q
  exact q

end Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
