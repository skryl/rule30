import Rule30.LampStopBorrowBellEighteenGuardCheck

/-!
The initial field is periodic, then a finite pressure trace leads
to the 18-tick receiver. The geometric placement and hold proofs
are those of the signed Q12 source. Here we test its prefixes
against the new marker.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
open Ruler (frame)
open Packet (Has evolve agree)
open Weighted (chunk)
open Zero (Pending)
open Rule30.LampStop.Borrow.Bell
set_option Elab.async false
set_option maxRecDepth 9200
set_option maxHeartbeats 24000000

variable {x y : Row} {j : Int} {n T t k : Nat} {a v : Bool}

theorem early (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row)
    (l : t+92≤nominal T) :
    Quiet (frame (lane x y j T) t) (pos (edge j T) (nominal T) t) := by
  obtain ⟨a,b,k,u,p,r,e,g⟩ := checkpoint T t d l
  rw [e]
  refine (clear j _ b).copy ?_
  intro i m f
  apply untouched h d u p r
  · unfold pos at m
    omega
  unfold pos edge west at *
  omega

theorem approach (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row)
    (l : k<96) :
    Quiet (frame (lane x y j T) (nominal T-96+k)) (edge j T+4-↑k) := by
  rw [Ruler.add]
  by_cases r : k<48
  · have u := Dial.advance (b:=178-2*k) (padded h d y) k (by omega)
    exact mismatch (d:=96-k) (e:=0) u (by omega) (by omega) (by omega) (front ⟨k,r⟩)
  have u := Dial.advance (b:=92-2*(k%12)) (placed h d y (k:=12*(k/12))
    (by omega) (by omega)) (k%12) (by omega)
  rw [←Ruler.add,show 12*(k/12)+k%12=k by omega] at u
  exact mismatch (d:=96-k) (e:=0) u (by omega) (by omega) (by omega) (rear ⟨k,l⟩ (by dsimp;omega))

theorem firstHalf (h : At x j n v) (l : k<66) :
    Quiet (frame x k) (j-92-↑k) := by
  by_cases a : k<wait n v
  · have g := Dial.advance (b:=80-k) (h.bank (k:=k/12) (by omega)) (k%12) (by omega)
    rw [←Ruler.add,show 12*(k/12)+k%12=k by omega] at g
    exact mismatch (d:=66-k) (e:=14) g (by omega) (by omega) (by omega) (dormant ⟨k,l⟩)
  have z : n=0 := by unfold wait at a;omega
  subst n
  let t := k-12*v.toNat
  have r : 12*v.toNat≤k := by unfold wait at a;omega
  obtain ⟨p,q⟩ := active v ⟨k,l⟩ r
  have u := Dial.advance (b:=80-k) (clip h.enter (t/3)
    (by dsimp at p; unfold t; omega)) (t%3) p
  rw [←Ruler.add,←Ruler.add,show 12*v.toNat+(3*(t/3)+t%3)=k by unfold t;omega] at u
  exact mismatch (d:=66-k) (e:=14) u (by omega) (by omega) (by omega) q

theorem middle (h : At x j n v)
    (w : Below x (Drive.target (Port.target j y) j) (j-24)) (l : k<102) :
    Quiet (frame x k) (j-92-↑k) := by
  by_cases p : k<66
  · exact firstHalf h p
  have g := (side h w).1
  have u := back (k:=k) (c:=clock) (s:=0x2a2deb43f252) (g.replace (Nat.le_refl _) ends)
    (by
      intro r t
      rw [show j-193+↑(49:Nat)=j-144 by omega]
      exact h.drive (by unfold poll;omega)) (by omega)
  exact mismatch (d:=101-k) (e:=0) u (by omega) (by omega) (by omega)
    (inner ⟨k,l⟩ (by dsimp;omega))

theorem finalStrip (h : Has x (j-193) 65 (Port.stock a v))
    (p : Below x (Zero.rewind Port.drive (j-193) 42 (receiver j)) (j-193))
    (l : k<42) :
    Quiet (frame x k) (j-194-↑k) := by
  by_cases r : k<14
  · have z := Dial.advance (b:=27) h k (by omega)
    exact mismatch (d:=13-k) (e:=14) z (by omega) (by omega) (by omega) (rightTest a v ⟨k,r⟩)
  have c := (Port.restore h p).1
  have g : Has (frame x 42) (j-236) 43 0x9018858969 := by
    intro i u
    rw [c _ (by omega)]
    exact border j i u
  have z := back (k:=k) (c:=Port.drive) (s:=0x5747094b8bd)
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
    (w : Below x (Drive.target (Port.target j (receiver j)) j) (j-24)) (l : k<144) :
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

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
