import Rule30.WatchHeadCanalDuplexTrial

/-! On the actual raw Queue installation, each pair of auxiliary
operands controls the stored generated bit. The first operand site
becomes the register site nine ordinary ticks later. Every single
operand edit on a positive restores the clock permanently. -/
namespace Rule30.SparseTag.Tide.Duplex
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Cable.Duplex (ticks station read)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

def atTrial (i : Nat) := run (physical B xs n b) (time xs n+9*i)
def cell (i : Nat) := point B xs n-7*↑i
def operand (i : Nat) (j : Bool) := Cable.Duplex.site (cell B xs n i) j
def above := run (inlet B xs n b).feed (u B xs n)

variable (a : size xs.length n≤B)
include a

theorem atLaunch : sample B xs n b=
    Cable.Duplex.launch (K B) (u B xs n) (checks B xs n) (above B xs n b) := by
  rw [sample,←moment B xs n a]
  exact (Cable.Duplex.installed _ _ _ (inlet B xs n b).feed).1

theorem held : above B xs n b (point B xs n)=b := by
  have g := contact B xs n b a
  rw [atLaunch B xs n b a,Cable.Duplex.launch,Cable.Duplex.board,
    Cable.Duplex.join,if_neg (by unfold point;omega)] at g
  exact g

theorem vertical (i : Nat) (l : i<count B xs n) :
    let m := cell B xs n i
    let z := atTrial B xs n b i
    let d := xs[i]?.getD false
    Cable.Duplex.read z m=(d,d) ∧ z m=b ∧ run z 9 (m-7)=b := by
  obtain ⟨ps,qs,g,v,e⟩ := Cable.Duplex.split xs l
  have h := fits B xs n xs xs
  rw [tests,e] at h
  have w := Cable.Duplex.vertical h (above B xs n b)
  dsimp only [station,ticks] at w
  rw [g,←point,held B xs n b a,v,Bool.and_true] at w
  have y : atTrial B xs n b i=run (sample B xs n b) (9*i) := run_add ..
  rw [atLaunch B xs n b a] at y
  rw [←e,show Cable.Duplex.records (count B xs n) xs xs=checks B xs n from rfl,←y] at w
  refine ⟨w.1,w.2.1,?_⟩
  dsimp only [cell]
  rw [w.2.2,w.2.1,Cable.Duplex.act,beq_self_eq_true,Bool.and_true]

theorem essential (i : Nat) (l : i<count B xs n) (j : Bool) :
    Silent (flipCell (atTrial B xs n b i) (operand B xs n i j)) (time xs n+9*i) := by
  obtain ⟨ps,qs,g,_,e⟩ := Cable.Duplex.split xs l
  have h := fits B xs n xs xs
  rw [tests,e] at h
  have w := Cable.Duplex.kill h rfl j (above B xs n b)
  dsimp only [station,ticks] at w
  rw [g,←point,←e,show Cable.Duplex.records (count B xs n) xs xs=checks B xs n from rfl,
    ←atLaunch B xs n b a] at w
  rw [moment B xs n a] at w
  rw [atTrial,run_add]
  exact w

end Rule30.SparseTag.Tide.Duplex
