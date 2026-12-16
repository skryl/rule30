import Rule30.HiddenTileHollyApexSocketCode
import Rule30.HiddenTileHollyApexBankCascade

/-! A four-cell input port for the stationary register. No other
part of the initial row needs to encode the selected data. -/
namespace Rule30.TagRelay.Apex.Bank.Socket
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Bud (Stored)
open Fir (view)
open Rule30.TagRelay.Sixteen.Switch (Program ticks distance eval execute)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def adapter : Program :=
  [.spin 15,.key false,.spin 5,.key false,.spin 10,.wide true,.spin 1,
    .key false,.spin 3,.key false,.key false,.spin 1,.wide false,.spin 6,.wide false,.spin 7]

def wire (y : Row) :=
  supply (Rule30.TagRelay.Sixteen.Switch.issue adapter (Lift.supply y))
def seed (y r : Row) (v : Nibble) : Row := fun j =>
  if j<0 then wire y j else if j<26 then (stamp v).testBit j.toNat else r (j-26)
def board (y r : Row) (v : Nibble) := view (seed y r v) (-1954)
def delay := 4714

variable {x y r : Row} {v : Nibble}

theorem geometry : ticks adapter=4063 ∧ Rule30.TagRelay.Sixteen.Switch.distance adapter=1688 := ⟨rfl,rfl⟩
theorem translate (v : Nibble) : Lift.arrive (eval adapter (arrive v))=phase v := by
  decide +revert +kernel

theorem staged (y r : Row) (v : Nibble) :
    Stored (seed y r v) (wire y) 26 (stamp v) := by
  constructor
  · intro j h;rw [seed,if_pos h]
  intro i h
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem pins (y r : Row) (v : Nibble) :
    board y r v 1954=a v ∧ board y r v 1955=b v ∧ board y r v 1958=c v ∧
      board y r v 1961=d v := by
  change (stamp v).testBit 0=a v ∧ (stamp v).testBit 1=b v ∧
    (stamp v).testBit 4=c v ∧ (stamp v).testBit 7=d v
  decide +revert +kernel

theorem unchanged (y r : Row) (v w : Nibble) (j : Int)
    (l : j≠1954) (m : j≠1955) (n : j≠1958) (p : j≠1961) :
    board y r v j=board y r w j := by
  rw [board,board,view,view,seed,seed]
  split
  · rfl
  split
  · have h : ∀z : Nibble,∀k : Fin 26,k.val≠0 → k.val≠1 → k.val≠4 → k.val≠7 →
        (stamp z).testBit k.val=(stamp 0).testBit k.val := by decide +kernel
    have e (z : Nibble) := h z ⟨(-1954+j).toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)
      (by dsimp;omega) (by dsimp;omega)
    exact (e v).trans (e w).symm
  rfl

theorem installed (g : Stored x (wire y) 26 (stamp v)) :
    Ready (view (run x delay) (-1954)) y (phase v) := by
  have p := captured (y:=Rule30.TagRelay.Sixteen.Switch.issue adapter (Lift.supply y)) g
  have z := Lift.landed (execute adapter p)
  have e : view (run (view (run (view (run x 208) (-96)) (ticks adapter))
      (-↑(Rule30.TagRelay.Sixteen.Switch.distance adapter))) 443) (-170)=view (run x delay) (-1954) := by
    funext k
    rw [geometry.1,geometry.2,Fir.view_run,Fir.view_run,←run_add,Fir.view_run,←run_add,
      view,view,view,view,delay]
    congr 1 <;> omega
  rwa [e,translate] at z

theorem enters (y r : Row) (v : Nibble) :
    Ready (run (board y r v) delay) y (phase v) := by
  rw [board,Fir.view_run]
  exact installed (staged _ _ _)

theorem shifts (r : Row) (v : Nibble) (k : Nat) :
    Cells (run (board control r v) (delay+(period*k+663))) (turn v k) := by
  rw [run_add]
  exact measured (enters _ _ _) _

theorem computes (r : Row) (v : Nibble) (k : Nat) :
    Cells (run (board Gate.control r v) (delay+(Gate.period*k+663))) (Gate.state v k) := by
  rw [run_add]
  exact Gate.measured (enters _ _ _) _

end Rule30.TagRelay.Apex.Bank.Socket
