import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualStart

/-!
Excluding the stationary marker during the extra two-tick copy.
The added four rays move the boundary between the two checks.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open Ruler (frame)
open Packet (Has evolve agree)
open Weighted (chunk)
open Guard (differs mismatch Quiet history)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 3300000
set_option maxRecDepth 4600

def inside (r : Nat) := history 53 clock 0x2a2deb43f2534 r

theorem ends : agree 53 seed (inside 102)=true := by decide +kernel
theorem inner : ∀r : Fin 102,64≤r.val → differs (inside r.val) (103-r.val) 0 := by decide +kernel
theorem dormant : ∀r : Fin 64,
    differs (evolve (Drive.stock (r.val/12)) (r.val%12)) (64-r.val) 14 := by decide +kernel
theorem active : ∀v : Bool,∀r : Fin 64,12*v.toNat≤r.val →
    let t := r.val-12*v.toNat
    let u := chunk 160 (Drive.front v) (t/3)
    78-r.val+2*(t%3)≤u.1 ∧ differs (evolve u.2 (t%3)) (64-r.val) 14 := by decide +kernel

variable {x y : Row} {j : Int} {n k : Nat} {v : Bool}

theorem firstHalf (h : At x j n v) (l : k<64) :
    Quiet (frame x k) (j-94-↑k) := by
  by_cases a : k<wait n v
  · have g := Dial.advance (b:=78-k) (h.bank (k:=k/12) (by omega)) (k%12) (by omega)
    rw [←Ruler.add,show 12*(k/12)+k%12=k by omega] at g
    exact mismatch (d:=64-k) (e:=14) g (by omega) (by omega) (by omega) (dormant ⟨k,l⟩)
  have z : n=0 := by unfold wait at a;omega
  subst n
  let t := k-12*v.toNat
  have r : 12*v.toNat≤k := by unfold wait at a;omega
  obtain ⟨p,q⟩ := active v ⟨k,l⟩ r
  have u := Dial.advance (b:=78-k) (clip h.enter (t/3)
    (by dsimp at p; unfold t; omega)) (t%3) p
  rw [←Ruler.add,←Ruler.add,show 12*v.toNat+(3*(t/3)+t%3)=k by unfold t;omega] at u
  exact mismatch (d:=64-k) (e:=14) u (by omega) (by omega) (by omega) q

theorem middle (h : At x j n v)
    (w : Below x (Drive.target (target j y) j) (j-24)) (l : k<102) :
    Quiet (frame x k) (j-94-↑k) := by
  by_cases p : k<64
  · exact firstHalf h p
  have g := (prepared h w).1.2
  have u := Guard.back (k:=k) (c:=clock) (s:=0x2a2deb43f2534) (g.replace (Nat.le_refl _) ends)
    (by
      intro r t
      rw [show j-197+↑(53:Nat)=j-144 by omega]
      exact h.drive (by unfold poll;omega)) (by omega)
  exact mismatch (d:=103-k) (e:=0) u (by omega) (by omega) (by omega)
    (inner ⟨k,l⟩ (by dsimp;omega))

def seen (r : Nat) := history 43 drive 0x3caec956e9e r
def receiver (j : Int) (y : Row) := view (Contact.launch y) (7-(j-197))

theorem endImage : agree 43 (Contact.patch >>> 84) (seen 44)=true := by decide +kernel
theorem rightTest : ∀a v : Bool,∀r : Fin 16,
    differs (evolve (stock a v) r.val) (15-r.val) 14 := by decide +kernel
theorem leftTest : ∀r : Fin 44,16≤r.val → differs (seen r.val) (44-r.val) 0 := by decide +kernel

variable {a : Bool}

theorem finalStrip (h : Has x (j-197) 69 (stock a v))
    (p : Below x (Zero.rewind drive (j-197) 44 (receiver j y)) (j-197))
    (l : k<44) :
    Quiet (frame x k) (j-196-↑k) := by
  by_cases r : k<16
  · have z := Dial.advance (b:=29) h k (by omega)
    exact mismatch (d:=15-k) (e:=14) z (by omega) (by omega) (by omega) (rightTest a v ⟨k,r⟩)
  have c := (restore h p).2.1
  have g : Has (frame x 44) (j-240) 43 (Contact.patch >>> 84) := by
    intro i u
    rw [Nat.testBit_shiftRight,c _ (by omega),receiver,view,←Contact.packed y (84+i) (by omega),
        show 7-(j-197)+(j-240+↑i)= -120+↑(84+i:Nat) by omega]
  have z := Guard.back (k:=k) (c:=drive) (s:=0x3caec956e9e)
    (g.replace (Nat.le_refl _) endImage) (by
      intro m l
      obtain ⟨w,u⟩ := shared a v ⟨m,l⟩
      have q := Dial.advance (b:=2) (clip h (m/3) (by dsimp at w;omega)) (m%3) w
      rw [←Ruler.add,show 3*(m/3)+m%3=m by omega] at q
      rw [show j-240+↑(43:Nat)=j-197 by omega]
      exact q.replace (Nat.le_refl _) u) (by omega)
  exact mismatch (d:=44-k) (e:=0) z (by omega) (by omega) (by omega)
    (leftTest ⟨k,l⟩ (by dsimp;omega))

theorem closing (h : At x j n v)
    (w : Below x (Drive.target (target j (receiver j y)) j) (j-24)) (l : k<146) :
    Quiet (frame x k) (j-94-↑k) := by
  by_cases p : k<102
  · exact middle h w p
  obtain ⟨u,b⟩ := prepared h w
  have g := finalStrip u.enter b (k:=k-102) (by omega)
  rw [←Ruler.add,show 102+(k-102)=k by omega,show j-196-↑(k-102:Nat)=j-94-↑k by omega] at g
  exact g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
