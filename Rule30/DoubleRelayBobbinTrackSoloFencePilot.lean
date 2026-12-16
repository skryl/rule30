import Rule30.DoubleRelayBobbinTrackSoloFenceJob

/-! A provisional ten-tick pilot after any protected prefix. All sampled columns before the pilot remain unchanged. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

theorem Keep.sample {x y : Row} {d t : Nat} (h : Keep x y d) (l : t<d) :
    run x t 11=run y t 11 :=
  light_cone (fun _ r _ => h _ (by omega))

theorem view_eq (x : Row) (d : Nat) : view 0 x d=run x d 11 := by
  rw [view,Nat.zero_add,Ruler.frame,Int.sub_add_cancel]

namespace Stage
variable {s : Job} (p : Stage s)

def finite (n : Nat) := fill (view 0) p.beginAt (fun d => flash (d-p.beginAt)) p.x n

theorem longer {n m : Nat} (l : n≤m) :
    Keep (p.finite n) (p.finite m) (p.beginAt+n) := by
  induction m with
  | zero => have e : n=0 := by omega
            subst n
            exact fun _ _=>rfl
  | succ m ih =>
    by_cases e : n=m+1
    · subst n;exact fun _ _=>rfl
    exact (ih (by omega)).join ((prior (view 0) (p.beginAt+m)
      (flash (p.beginAt+m-p.beginAt)) (p.finite m)).small (by omega))

def pilot : Row := fun i => p.finite ((11-i).toNat+1) i

theorem fixed (n : Nat) : Keep (p.finite n) p.pilot (p.beginAt+n) := by
  intro i l
  rcases Nat.le_total n ((11-i).toNat+1) with a|a
  · exact p.longer a i l
  exact (p.longer a i (by omega)).symm

theorem keeps : Keep p.x p.pilot p.beginAt := p.fixed 0

theorem plays (d : Nat) : run p.pilot (p.beginAt+d) 11=flash d := by
  have h := (filled (direct 0) p.beginAt (fun j => flash (j-p.beginAt)) p.x (d+1)).2
    (p.beginAt+d) (by omega) (by omega)
  rw [←(p.fixed (d+1)).sample (by omega),←view_eq]
  simpa only [Nat.add_sub_cancel_left] using h

theorem opens {T : Nat} (v : T%31≠0) :
    ¬∀i≥(11:Int)-↑p.beginAt-↑T-9,Ruler.frame p.pilot T i=p.pilot i := by
  apply lower (A:=0) (C:=p.beginAt) _ v
  intro t _
  rw [Nat.zero_add,Ruler.frame,Int.sub_add_cancel,p.plays]

theorem upper (i : Int) (l : 38≤i) : p.pilot i=s.east i :=
  (p.keeps i (by omega)).symm.trans (p.header i l)

theorem returns (i : Int) (l : 38≤i) :
    Ruler.frame p.pilot s.period i=p.pilot i :=
  (Ruler.same p.upper _ i l).trans ((s.header i l).trans (p.upper i l).symm)

end Stage

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
