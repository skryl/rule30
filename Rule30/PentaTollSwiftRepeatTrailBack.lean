import Rule30.PentaTollSwiftRepeatTrail
import Rule30.PentaTollEyeAlarm

/-! During the approach to a launch, a 010 in the periodic
background moves 46 positions in five inverse steps. The five
phases suffice to follow a high into the preceding circuit. -/
namespace Rule30.Penta.Toll.Swift.Trail
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (rail)
open Rule30.Rotor.Front.Pair.Compass (stock bit)
open Routing.Sync
set_option Elab.async false
set_option maxHeartbeats 4000000

def stop (r : Nat) : Int :=
  if r=0 then -44 else if r=1 then -50 else if r=2 then -54 else if r=3 then -57 else -69
def lip (d : Nat) := stop (d%5)-46*↑(d/5:Nat)
def sky (d : Nat) := stock (2119-d)
def approach (d : Nat) : Int := -5530-↑d+lip d+1

theorem widths (d : Nat) : lip (d+1)+3≤lip d := by
  have e : (d+1)/5=if d%5=4 then d/5+1 else d/5 := by split <;> omega
  have f : (d+1)%5=if d%5=4 then 0 else d%5+1 := by split <;> omega
  have u : d%5=0 ∨ d%5=1 ∨ d%5=2 ∨ d%5=3 ∨ d%5=4 := by omega
  rcases u with h|h|h|h|h <;> simp [lip,e,f,h,stop] <;> omega

theorem bounds (d : Nat) (l : d≤1200) :
    -11110≤lip d ∧ lip d≤ -44 := by
  unfold lip stop
  repeat' first | split | omega

theorem marks (d : Nat) (l : d≤1200) : Mark (sky d) (lip d) := by
  have table : ∀r : Fin 5,
      let i := 1184+stop r-11*(r.val:Int)
      bit i=false ∧ bit (i+1)=true ∧ bit (i+2)=false := by decide +kernel
  let r : Fin 5 := ⟨d%5,by omega⟩
  let i : Int := 1184+stop r-11*(r.val:Int)
  have h : bit i=false ∧ bit (i+1)=true ∧ bit (i+2)=false := table r
  have a : r.val=d%5 := rfl
  have u : stop r=stop (d%5) := rfl
  unfold Mark sky stock
  rw [bit.same (j:=i) (by unfold i lip;rw [u];omega),
      bit.same (i:=95+(lip d+1)+11*↑(2119-d:Nat)) (j:=i+1) (by unfold i lip;rw [u];omega),
      bit.same (i:=95+(lip d+2)+11*↑(2119-d:Nat)) (j:=i+2) (by unfold i lip;rw [u];omega)]
  exact h

theorem today (d : Nat) (l : d<1200) : slide (sky (d+1)) 1=sky d := by
  funext i
  rw [one,sky,sky,show 2119-d=2119-(d+1)+1 by omega,stock.next]
  rfl

def scene (x : Row) (k d : Nat) : Row :=
  fun j => run x (anchor k-d) (-5530-↑d+j)

theorem next (x : Row) (k d : Nat) (l : d<1200) :
    slide (scene x k (d+1)) 1=scene x k d := by
  funext j
  have a : 11235≤anchor k := by unfold anchor;omega
  change run (fun i => run x (anchor k-(d+1)) (-5530-↑(d+1:Nat)+i)) 1 (j+1)=_
  rw [show (fun i => run x (anchor k-(d+1)) (-5530-↑(d+1:Nat)+i))=
    Fir.view (run x (anchor k-(d+1))) (-5530-↑(d+1:Nat)) from rfl,
    Fir.view_run,Fir.view,←run_add,scene,show anchor k-(d+1)+1=anchor k-d by omega]
  congr 1
  omega

variable {x : Row} {v : Nat → Rule30.Two.Feedback.Five.State}

theorem first (h : Eye.Watch x v) (k : Nat) (i : Int)
    (lo : -52177≤i) (hi : i< -29) : scene x k 0 i=sky 0 i := by
  obtain ⟨y,g⟩ := h.starts k
  obtain ⟨_,z,t,e⟩ := g.free
  have r := (e i (by unfold rail;omega)).trans (t.1 i (by omega))
  rw [Holly.Home.low,if_pos hi,Holly.Home.start,Fir.view,
    fixed,Fir.view_run,Fir.view,←run_add] at r
  rw [scene,Nat.sub_zero,Int.natCast_zero,Int.sub_zero,sky]
  rw [show depart k+965=anchor k by unfold depart anchor;omega,
      show (-4740:Int)+(-790+i)= -5530+i by omega] at r
  rw [r,stock,stock]
  apply bit.same
  omega

theorem strip (h : Eye.Watch x v) (k d : Nat) (l : d≤1200) :
    Strip (sky d) (scene x k d) (scene x k d) (-52177) (lip d+3) := by
  induction d with
  | zero => exact ⟨fun _ _ => rfl,fun i a b => first h k i a (by change i< -44+3 at b;omega)⟩
  | succ d ih =>
    have s := ih (by omega)
    have r := marks d (by omega)
    rw [←today d l,←next x k d l] at s
    rw [←today d l] at r
    exact (undo s r (by have := bounds d (by omega);omega)).shrink (widths d)

theorem approachHigh (h : Eye.Watch x v) (k d : Nat) (l : d≤1200) :
    -18000≤approach d ∧ approach d<0 ∧ run x (anchor k-d) (approach d)=true := by
  have g := bounds d l
  have r := ((strip h k d l).base (lip d+1) (by omega) (by omega)).trans (marks d l).2.1
  unfold approach
  rw [Int.add_assoc]
  exact ⟨by omega,by omega,r⟩

end Rule30.Penta.Toll.Swift.Trail
