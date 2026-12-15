import Rule30.HiddenTileWillowWindow

/-! The generated positive aperture straddles the first command
of the release. The incoming register is restored for both
paths before this command acts on it. -/
namespace Rule30.HiddenTile.Willow
open Two.Feedback.Control.Dense (load)
open Two.Feedback.Five (Held packet)
open Recurrent (frame frame_add)
open Birch (Reads)
open Watched.Control.Motion.Vault.Ray (walk)

def Ready (x : Row) (i : Slot) (b : Bool) (y : Row) :=
  Held x (load (program b) y) (encode i)
def Mouth (z : Row) (i : Slot) (b : Bool) (y : Row) :=
  Held z (load (trail b) y) (held i)

variable {x y z : Row} {b : Bool} {i : Slot}

theorem Ready.mouth (h : Ready x i b y) : Mouth (frame x 8) i b y := by
  have p : load (program b) y=load (lead b) (load (trail b) y) := by cases b <;> rfl
  rw [Ready,p] at h
  exact enter h

theorem Ready.send (h : Ready x i b y) : Held (frame x 12) y (result b i) := by
  rw [show 12=8+4 by decide,frame_add]
  exact exit h.mouth

theorem Mouth.upper (g : Mouth z i b y) : z 0=false := by
  have a := g.data 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  exact a.symm.trans ((by decide : ∀j : Slot,(packet (held j)).testBit 0=false) i)

theorem Mouth.gate (g : Mouth z i b y) (j : Int) (l : -76≤j) (u : j<0) :
    z j=(Willow.gate b).testBit (j+76).toNat := by
  have a := active g.base (j+76).toNat (by omega)
  rwa [show (-76:Int)+↑(j+76).toNat=j by omega] at a

theorem Mouth.select (g : Mouth z i b y) : z (-11)=(!b) := by
  rw [g.gate _ (by decide) (by decide)]
  cases b <;> decide

theorem late (x : Row) (j : Int) :
    Ruler.frame (tape x) 98 j=frame x 8 (j-38) := by
  rw [location,frame,show 6+98=13*8 by decide];congr 1;omega

set_option maxRecDepth 4000
theorem Mouth.launch (g : Mouth (frame x 8) i true y) : Reads reader (tape x) 49 3 [true] := by
  refine band.reads (n:=49) (j:=3) (w:=[true]) (k:=15) (m:=51) ?_ rfl tap9
  change band (Ruler.frame (tape x) 98) 15 51
  constructor
  · intro j l u
    have h : (Willow.gate true >>> 54)%2^20=(walk header 102 >>> 16)%2^20 := by decide +kernel
    have a := congrArg (fun r : Nat => r.testBit (j.toNat-16)) h
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (show j.toNat-16<20 by omega),
      Bool.true_and,Nat.testBit_shiftRight] at a
    rw [late,g.gate _ (by omega) (by omega),show (j-38+76).toNat=54+(j.toNat-16) by omega,
      a,show 16+(j.toNat-16)=j.toNat by omega,show j=(0:Int)+↑j.toNat by omega]
    rw [show ((0:Int)+↑j.toNat).toNat=j.toNat by omega]
    exact (top.run 102 j.toNat).symm
  rw [Rotor.tick,late,late,late,show (36:Int)+2-38=0 by decide,g.upper,
      g.gate _ (by decide) (by decide),g.gate _ (by decide) (by decide)]
  decide

theorem Ready.raw (h : Ready x i b y) : Event (tape x) b := by
  have p := input h.base
  refine ⟨writer p,?_⟩
  cases b
  · exact stop p
  exact h.mouth.launch

end Rule30.HiddenTile.Willow
