import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardMiddle
import Rule30.LampStopBorrowToggleContactPatch

/-!
The last 42 ticks of the prelude. Only the upper 43 bits of the
stationary controller's fixed launch strip are needed here.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open Packet (Has evolve agree)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

def seen (r : Nat) := history 43 Port.drive 0x574716c990e r
def receiver (j : Int) (y : Row) := view (Contact.launch y) (7-(j-193))

theorem endImage : agree 43 (Contact.patch >>> 84) (seen 42)=true := by decide +kernel
theorem rightTest : ∀a v : Bool,∀r : Fin 14,
    differs (evolve (Port.stock a v) r.val) (13-r.val) 14 := by decide +kernel
theorem leftTest : ∀r : Fin 42,14≤r.val → differs (seen r.val) (42-r.val) 0 := by decide +kernel

variable {x y : Row} {j : Int} {n k : Nat} {v a : Bool}

theorem finalStrip (h : Has x (j-193) 65 (Port.stock a v))
    (p : Below x (Zero.rewind Port.drive (j-193) 42 (receiver j y)) (j-193))
    (l : k<42) :
    Quiet (frame x k) (j-194-↑k) := by
  by_cases r : k<14
  · have z := Dial.advance (b:=27) h k (by omega)
    exact mismatch (d:=13-k) (e:=14) z (by omega) (by omega) (by omega) (rightTest a v ⟨k,r⟩)
  have c := (Port.restore h p).1
  have g : Has (frame x 42) (j-236) 43 (Contact.patch >>> 84) := by
    intro i u
    rw [Nat.testBit_shiftRight,c _ (by omega),receiver,view,←Contact.packed y (84+i) (by omega),
        show 7-(j-193)+(j-236+↑i)= -120+↑(84+i:Nat) by omega]
  have z := back (k:=k) (c:=Port.drive) (s:=0x574716c990e)
    (g.replace (Nat.le_refl _) endImage) (by
      intro m l
      obtain ⟨w,u⟩ := Port.shared a v ⟨m,l⟩
      have q := Dial.advance (b:=2) (clip h (m/3) (by dsimp at w;omega)) (m%3) w
      rw [←Ruler.add,show 3*(m/3)+m%3=m by omega] at q
      rw [show j-236+↑(43:Nat)=j-193 by omega]
      exact q.replace (Nat.le_refl _) u) (by omega)
  exact mismatch (d:=42-k) (e:=0) z (by omega) (by omega) (by omega)
    (leftTest ⟨k,l⟩ (by dsimp;omega))

theorem closing (h : At x j n v)
    (w : Below x (Drive.target (Port.target j (receiver j y)) j) (j-24)) (l : k<144) :
    Quiet (frame x k) (j-92-↑k) := by
  by_cases p : k<102
  · exact middle h w p
  obtain ⟨u,b⟩ := side h w
  have z : Has (frame x 102) (j-144) 16 (Parity.phase (decide (n=0)) v) := by
    rw [Parity.phase]
    split
    next e =>
      rw [decide_eq_true_eq] at e
      subst n
      exact h.output
    next e =>
      rw [decide_eq_true_eq] at e
      exact h.before (k:=0) (by omega)
  rw [←show j-193+↑(49:Nat)=j-144 by omega] at z
  have g := finalStrip (a:=decide (n=0)) (v:=v) (u.append z) b (k:=k-102) (by omega)
  rw [←Ruler.add,show 102+(k-102)=k by omega,show j-194-↑(k-102:Nat)=j-92-↑k by omega] at g
  exact g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
