import Rule30.PentaTollSwiftRingEntry

/-! A fixed finite installation. Only a thirteen-site eastern word
varies, with its right period chosen independently of both bits. -/
namespace Rule30.Penta.Toll.Swift.Ring
open Rule30.HiddenTile.Holly.Home (period)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (Determined determines)
set_option Elab.async false

def window := 344+period*8

theorem determined : Determined (row false false) (-1-↑window) (2*window) := by
  have f : Input (row false false) false false := fun _ _ => rfl
  have ready := f.reached
  have u := ready.atTurn 8
  have s : Toll.supply gear 8=Toll.supply gear 0 := repeats.same
  rw [Toll.Ready,s] at u
  apply determines (s:=344) (d:=period*8) (by unfold period;omega) (by unfold window;omega)
  intro i l
  have g := u.base (i+↑window) (by omega)
  have b := ready.base (i+↑window) (by omega)
  rw [right,right,show i+↑(period*8:Nat)+↑(344:Nat)=i+↑window by unfold window;omega,
    window,run_add]
  exact g.trans b.symm

def front : Row := fun i => if i<208 then row false false i else false
def stock := Diagonal.Packets.Spatial.encode (row false false) window (2*window) 208 (fun _ => front)
def board (east : Period) := Eye.appendInput stock east
def word (a b : Bool) := List.ofFn (fun i : Fin 13 => row a b (208+↑i.val))

theorem built : stock.row []=front := by
  apply determined.encoded (m:=208) (f:=fun _ => front)
  · intro i l; rw [front,if_pos (by omega)]
  intro i l; rw [front,if_neg (by omega)]

theorem edge : stock.start []+↑(stock.data []).length=208 := by
  simp only [stock,Diagonal.Packets.Spatial.encode,List.length_ofFn]
  omega

theorem size (a b : Bool) : (word a b).length=13 := List.length_ofFn

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem literal (a b : Bool) :
    word a b=(if b then [false,true,true,false,false,true,true,false,true,false,false,false]
      else [true,true,true,true,true,true,true,true,true,true,false,false])++[a] := by
  cases a <;> cases b <;> decide +kernel

theorem installed (east : Period) (a b : Bool) : Input ((board east).row (word a b)) a b := by
  intro i l
  by_cases u : i<208
  · rw [board,Eye.appendInput_left stock _ _ i (by rw [edge];exact u),built,
      front,if_pos u,common a b i u]
  let k := (i-208).toNat
  have z : (208:Int)+↑k=i := by unfold k;omega
  have m := Eye.appendInput_right stock east (word a b) k
  rw [edge,z,dif_pos (by rw [size];omega)] at m
  simp only [word,List.getElem_ofFn,z] at m
  exact m

theorem eastern (east : Period) (a b : Bool) (i : Nat) :
    (board east).row (word a b) (221+↑i)=east.read i := by
  have m := Eye.appendInput_right stock east (word a b) (13+i)
  rw [edge,show (208:Int)+↑(13+i:Nat)=221+↑i by omega,
    dif_neg (by rw [size];omega),size,Nat.add_sub_cancel_left] at m
  exact m

end Rule30.Penta.Toll.Swift.Ring
