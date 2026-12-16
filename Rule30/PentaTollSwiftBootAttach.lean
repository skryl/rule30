import Rule30.PentaTollSwiftBootCycleRow

/-! Attach a returning western receiver to the fixed site-220
launcher. Only the period of its negative half-row is needed for
the initial encoding. The initial register and the entire eastern
tail remain arbitrary. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Attach
open Rule30.HiddenTile
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (Determined determines)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def row (y : Row) (b : Bool) (w : List Bool) : Row := fun i =>
  if i< -59 then Ring.west y (i+59) else Loop.row b w i
def front (y : Row) : Row := fun i => if i<220 then row y false [] i else false
def stock (y : Row) (d : Nat) :=
  Diagonal.Packets.Spatial.encode (row y false []) (344+d) (2*(344+d)) 220 (fun _ => front y)
def rig (y : Row) (d : Nat) := Eye.appendInput (stock y d) Preload.zeros

def Restored (y : Row) (d : Nat) :=
  0<d ∧ ∀i : Int,i<0 → run (row y false []) (344+d) i=run (row y false []) 344 i

theorem read (y : Row) (b : Bool) (w : List Bool) : row y b w 220=b := by
  rw [row,if_neg (by decide),Loop.read]

theorem starts (p : Program) (s : Menu) (e : s 0=none) (b : Bool) (w : List Bool) :
    Ready (run (row (supply p s 0) b w) 344) p s 0 (false,b) := by
  let x := row (supply p s 0) b w
  have f : Eye.Edge (Fir.view x (-59)) false := by
    intro k l
    rw [Fir.view,show x=row (supply p s 0) b w from rfl,row,if_neg (by omega),
      Loop.row,if_pos (by omega),Loop.left,if_neg (by omega),
      show ((-59:Int)+(0+↑k)+59).toNat=k by omega]
  have q := Ring.settle (y:=supply p s 0) f (by
    intro i g
    rw [Fir.view,show x=row (supply p s 0) b w from rfl,row,if_pos (by omega),
      show (-59:Int)+i+59=i by omega])
  have m (z : Row) : Fir.view (Fir.view z (-59)) 59=z := by
    funext j
    rw [Fir.view,Fir.view,←Int.add_assoc]
    simp
  rw [drift,Fir.view_run,m,Fir.view,show (-59:Int)+279=220 by decide,
    show x=row (supply p s 0) b w from rfl,read] at q
  rw [Ready,face,show openGroup s 0=true by simp [openGroup,fresh,e],cold]
  exact q

variable {y : Row} {d : Nat}

theorem Restored.determined (h : Restored y d) :
    Determined (row y false []) (-1-↑(344+d:Nat)) (2*(344+d)) := by
  apply determines (s:=344) (d:=d) h.1 (by omega)
  intro i l
  have g := h.2 (i+↑(344+d:Nat)) (by omega)
  rw [right,right,show i+↑d+↑(344:Nat)=i+↑(344+d:Nat) by omega]
  exact g

theorem Restored.built (h : Restored y d) : (stock y d).row []=front y := by
  apply h.determined.encoded (m:=220) (f:=fun _ => front y)
  · intro i l
    rw [front,if_pos (by omega)]
  intro i l
  rw [front,if_neg (by omega)]

theorem edge (y : Row) (d : Nat) :
    (stock y d).start []+↑((stock y d).data []).length=220 := by
  simp only [stock,Diagonal.Packets.Spatial.encode,List.length_ofFn]
  omega

theorem Restored.installed (h : Restored y d) (b : Bool) (w : List Bool) :
    (rig y d).row (b::w)=row y b w := by
  funext i
  by_cases l : i<220
  · rw [rig,Eye.appendInput_left _ _ _ _ (by rw [edge];exact l),h.built,
      front,if_pos l,row,row]
    split
    · rfl
    rw [Loop.row,Loop.row,if_pos l,if_pos l]
  by_cases e : i=220
  · subst i
    have g := Eye.appendInput_right (stock y d) Preload.zeros (b::w) 0
    rw [edge,Int.natCast_zero,Int.add_zero,dif_pos (by simp)] at g
    rw [read]
    exact g
  let j := (i-221).toNat
  have g := Eye.appendInput_right (stock y d) Preload.zeros (b::w) (j+1)
  rw [edge,show (220:Int)+↑(j+1:Nat)=i by unfold j;omega] at g
  rw [rig,g,row,if_neg (by omega),Loop.row,if_neg l,if_neg e]
  simp [j,Period.read,Preload.zeros]

end Rule30.Penta.Toll.Swift.Hold.Boot.Attach
