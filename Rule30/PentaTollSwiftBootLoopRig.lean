import Rule30.PentaTollSwiftBootLoop

/-! A fixed finite installation for the isolated-contact transfer.
Append the single data bit followed by a common optional tail. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Loop
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (Determined determines)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def window := 417566+139074*10

theorem determined : Determined (row false []) (-1-↑window) (2*window) := by
  have e := (sent false []).2.2.2.2
  have u := e.live 10
  have t := e.live 7
  have s : supply Remote.cards Remote.menu 10=supply Remote.cards Remote.menu 7 := Remote.fixed.2
  apply determines (s:=417566+139074*7) (d:=139074*3) (by decide) (by unfold window;omega)
  intro i l
  have g := u.base (i+↑window) (by omega)
  have b := t.base (i+↑window) (by omega)
  rw [s,←run_add] at g
  rw [←run_add] at b
  rw [right,right,show i+↑(139074*3:Nat)+↑(417566+139074*7:Nat)=i+↑window by unfold window;omega]
  exact g.trans b.symm

def front : Row := fun i => if i<220 then left i else false
def stock := Diagonal.Packets.Spatial.encode (row false []) window (2*window) 220 (fun _ => front)
def rig := Eye.appendInput stock Preload.zeros

theorem built : stock.row []=front := by
  apply determined.encoded (m:=220) (f:=fun _ => front)
  · intro i l
    rw [front,row,if_pos (by omega),if_pos (by omega)]
  intro i l
  rw [front,if_neg (by omega)]

theorem edge : stock.start []+↑(stock.data []).length=220 := by
  simp only [stock,Diagonal.Packets.Spatial.encode,List.length_ofFn]
  omega

theorem installed (b : Bool) (w : List Bool) : rig.row (b::w)=row b w := by
  funext i
  by_cases l : i<220
  · rw [rig,Eye.appendInput_left stock _ _ _ (by rw [edge];exact l),built,
      front,if_pos l,row,if_pos l]
  by_cases e : i=220
  · subst i
    have g := Eye.appendInput_right stock Preload.zeros (b::w) 0
    rw [edge,Int.natCast_zero,Int.add_zero,dif_pos (by simp)] at g
    rw [read]
    exact g
  let j := (i-221).toNat
  have h := Eye.appendInput_right stock Preload.zeros (b::w) (j+1)
  rw [edge,show (220:Int)+↑(j+1:Nat)=i by unfold j;omega] at h
  rw [rig,h,row,if_neg l,if_neg e]
  simp [j,Period.read,Preload.zeros]

private theorem overall (r : Row) (n : Nat) (b : Bool) (w : List Bool) :
    let e := Diagonal.Packets.Spatial.encode r n (2*n) 220 (fun _ => front)
    let use := Eye.appendInput e Preload.zeros
    (use.data (b::w)).length+use.left.bits.length ≤ n+221+w.length+2^(2*n) := by
  have h := Diagonal.Packets.Spatial.budget r n (2*n) 220 (fun _ => front) []
  simp only [Eye.appendInput,List.length_append,List.length_cons]
  omega

theorem cost (b : Bool) (w : List Bool) :
    (rig.data (b::w)).length+rig.left.bits.length ≤ window+221+w.length+2^(2*window) :=
  overall (row false []) window b w

end Rule30.Penta.Toll.Swift.Hold.Boot.Loop
