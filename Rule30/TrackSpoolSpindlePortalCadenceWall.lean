import Rule30.TrackSpoolSpindlePortalCadenceCause

/-!
One period-31 eastern exterior issues the required pulse forever.
The rest of the line strictly west of the 45-cell device is free.
The phase selector and all four data bits remain live on every
later visit without another copy of the input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence

def wallpaper : Nat := 0x3c74543
def copies : Nat := wallpaper + wallpaper*2^31
def Wall (x : Row) (j : Int) : Prop :=
  ∀r : Nat, x (j+1+↑r)=wallpaper.testBit (r%31)
def board (s : State) (y : Row) : Row := fun i=>
  if 38<i then wallpaper.testBit ((i-39).toNat%31)
  else if -6≤i then (word s).testBit (38-i).toNat else y i

variable {x : Row} {j : Int}

theorem installed (s : State) (y : Row) :
    Wall (board s y) 38 ∧ Holds (board s y) 38 s := by
  constructor
  · intro r
    rw [board,if_pos (by omega),show ((38:Int)+1+↑r-39).toNat=r by omega]
  intro i l
  rw [board,if_neg (by omega),if_pos (by omega),show ((38:Int)-(38-↑i)).toNat=i by omega]

theorem Wall.known (w : Wall x j) (k : Nat) :
    Packet.Has x (j+1+↑(31*k:Nat)) 62 copies := by
  have u : ∀i : Fin 62,copies.testBit i.val=wallpaper.testBit (i.val%31) := by decide +kernel
  intro i l
  rw [Int.add_assoc,←Int.natCast_add,w,show (31*k+i)%31=i%31 by omega]
  exact u ⟨i,l⟩

theorem Wall.returns (w : Wall x j) : Wall (Ruler.frame x 15) j := by
  have u : Packet.agree 31 (Packet.evolve copies 15) wallpaper := by decide +kernel
  intro i
  have h := ((w.known (i/31)).after (m:=31) 15 (by decide)).replace (by decide) u
  rw [Ruler.frame,h _ (by omega)]
  congr 1;omega

theorem Wall.supplies (w : Wall x j) : Drives x j pulse.reverse := by
  have h : ∀i : Fin pulse.reverse.length,
      (Packet.evolve copies i.val).testBit 0=pulse.reverse[i.val].bit ∧
      ((Packet.evolve copies i.val).testBit 0 || (Packet.evolve copies i.val).testBit 1)
        =pulse.reverse[i.val].opened := by decide +kernel
  intro t l
  have a : t<15 := l
  have p := (w.known 0).after (m:=2) t (by omega)
  have r := h ⟨t,l⟩
  have f : Ruler.frame x t (j+1)=(Packet.evolve copies t).testBit 0 := by
    rw [Ruler.frame,p _ (by decide)];congr 1;omega
  have g : Ruler.frame x t (j+2)=(Packet.evolve copies t).testBit 1 := by
    rw [Ruler.frame,p _ (by decide)];congr 1;omega
  rw [f,g];exact r

theorem Wall.repeated (w : Wall x j) (k : Nat) : Wall (Ruler.frame x (15*k)) j := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact w
  | succ k ih => rw [Nat.mul_succ,Ruler.add];exact ih.returns

theorem Wall.clock (w : Wall x j) (n : Nat) : Beats x j n :=
  fun k _=>(w.repeated k).supplies

theorem forever (s : State) (y : Row) (k : Nat) :
    let x := board s y
    Holds (Ruler.frame x (15*k)) 38 (states s k) ∧
    Rule30.run x (15*k+3) (-5+↑(15*k+3:Nat))=result (states s k) ∧
    Rule30.run x (15*(k+1)) (-5+↑(15*(k+1):Nat))=result (states s k) := by
  obtain ⟨w,h⟩ := installed s y
  exact ⟨h.later (w.clock k) (Nat.le_refl _),h.physical (w.clock (k+1)) (by omega)⟩

end Cadence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
