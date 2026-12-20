import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeEight
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeInstall

/-!
Prepare one complete row. A signed deadline supplies the sole
control bit for a separately chosen three-bit starting value.
The western background has period 36 for all choices.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
open Rule30.Transit.West
open Ruler (frame)
open Zero (Pending)
set_option maxRecDepth 7600
set_option maxHeartbeats 3100000

def face (e u q : Bool) : Row := fun i => if i≤0 then tape (load e u q) i else false
def plan (j : Int) (e u q : Bool) := view (face e u q) (15-(j-193))
def prewire (x : Row) (j : Int) (t : Nat) (e u q : Bool) :=
  Port.mount x (plan j e u q) j t
def seat (x : Row) (j : Int) (t : Nat) (e u q : Bool) :=
  view (prewire x j t e u q) (offset j (t+144))
def mount (x : Row) (T m : Nat) (e u q : Bool) :=
  seat (Guard.beam x T m Guard.sense) (site T m Guard.sense.length)
    (epoch T m Guard.sense.length) e u q

variable {x y : Row} {j : Int} {t n T L m : Nat} {v b e u q : Bool}

theorem Loader.tail (h : Loader (ray x t) b e u q) (a : 3∣t) (j : Int)
    (l : j≤ -(↑(36*(t+1218):Nat):Int)) : x j=wall j := by
  have g := h.post.prior
  rw [tape] at g
  have f : Tail (ray x (t+1218)) 0 (0+(t+1218)) := by
    intro k _
    rw [edge,fixed (by omega)]
    exact g _ (by omega)
  have z := rewindTail f (-j).toNat (by omega)
  simp only [edge,ray,Rule30.run,Int.natCast_zero,Int.sub_zero,show -(↑(-j).toNat:Int)=j by omega] at z
  exact z

theorem loaded (l : ∀i,i<j-193 → frame y n i=plan j e u q i)
    (d : frame y n (j-193)=(!b)) : Loader (view (frame y n) (j-193-15)) b e u q := by
  let z := view (frame y n) (j-193-15)
  have f (i : Int) (m : i<15) : z i=face e u q i := by
    rw [show z i=frame y n (j-193-15+i) from rfl,l _ (by omega),plan,view,
      show 15-(j-193)+(j-193-15+i)=i by omega]
  refine ⟨fun i a=>(f _ (by omega)).trans (if_pos a),?_⟩
  intro i a
  change i<15 at a
  change (Gates.acc (!b)).testBit i=z (1+↑i)
  by_cases h : i=14
  · subst i
    unfold z
    rw [view,show j-193-15+(1+↑(14:Nat))=j-193 by omega,d]
    exact (by decide : ∀z:Bool,(Gates.acc z).testBit 14=z) _
  rw [f _ (by omega),face,if_neg (by omega)]
  exact (by decide +kernel : ∀z:Bool,∀k:Fin 14,(Gates.acc z).testBit k.val=false) _
    ⟨i,by omega⟩

theorem fill (h : Pending x j (t+wait n v) true) (s : 12∣t)
    (a : (decide (n=0) && !v)=(!b)) (e u q : Bool) :
    Loader (ray (seat x j t e u q) (t+144)) b e u q := by
  obtain ⟨l,d⟩ := Port.release h s (plan j e u q)
  have r : ray (seat x j t e u q) (t+144)=view (frame (prewire x j t e u q) (t+144)) (j-193-15) := by
    funext i
    rw [ray,seat,Guard.probe,view,offset,show j-193-15+2*↑(t+144:Nat)+(i-↑(t+144:Nat))-↑(t+144:Nat)=
      j-193-15+i by omega]
  rw [r]
  exact loaded l (d.trans a)

theorem sign (b : Bool) (l : 0<m) :
    (decide (m*(count Guard.sense b).toNat=0) && !Meter.value Guard.sense b)=(!b) := by
  have z : decide (m*(count Guard.sense b).toNat=0)=decide (count Guard.sense b=0) := by
    have := Guard.logic.1 b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero]
    omega
  rw [z]
  exact Guard.logic.2 b

theorem start (h : Bank.Boot x T L b) (l : 0<m) (e u q : Bool) :
    3∣issuedAt T m ∧ Loader (ray (mount x T m e u q) (issuedAt T m)) b e u q := by
  obtain ⟨a,p⟩ := across h m Guard.sense (Guard.logic.1 _)
  exact ⟨by unfold issuedAt date;omega,fill (Zero.pending p) a (sign b l) e u q⟩

theorem preserveInput (x : Row) (T m : Nat) (e u q : Bool) :
    Agree (home (mount x T m e u q) T m Guard.sense.length) x 0 := by
  intro i l
  have f := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [home,view,mount,seat,view,shift,date,Int.add_neg_cancel_left,
    prewire,Port.mount,Drive.board,if_neg (by unfold site;omega),
    Guard.beam,Meter.mount,if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
