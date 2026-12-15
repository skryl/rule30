import Rule30.TwoFiveVelocityChain

/-! A fixed-time Toffoli gate on three independent literal sites.
All three results have true right guards. An arbitrary lower strip
is restored in place, and no higher bit beyond the signal is read
in constructing the input. -/
namespace Rule30.Two.Feedback.Five.Toffoli
open Rotor.Front.Pair.Compass.DoubleTape (Returns)
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped (density)
open Packet Plan.Packed
open Ruler (frame)
open Routing.Op (Pins)

def period (w : Nat) := 1024*Arrival.scale w
def code (a c : Bool) := 1256018+a.toNat+8*c.toNat
def base (a c : Bool) (y : Row) : Row := fun j =>
  if j<0 then y j else (code a c).testBit j.toNat
def Ready (x : Row) (w t : Nat) (a c : Bool) (y : Row) :=
  ∀ j : Int, -(w:Int)≤j → j<2*t → x j=base a c y j

private def pre (a c : Bool) := 1180540+a.toNat-6*c.toNat
private def payload (a c q : Bool) := 594+(a ^^ (q && !c)).toNat+8*c.toNat+196*q.toNat

variable {x y : Row} {a c : Bool} {w t s : Nat} {j : Int}

theorem period.pos (w : Nat) : 0<period w :=
  Nat.mul_pos (by decide) (Arrival.scale.pos _)

theorem duration (pos : 0<t) (d : period w ∣ t) : 1024≤t :=
  Nat.le_of_dvd pos (Nat.dvd_trans (Nat.dvd_mul_right _ _) d)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem cycle (a c : Bool) :
    evolve (code a c) 1024=code a c ∧ evolve (code a c) 1012=pre a c := by
  decide +revert +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem tab (a c q : Bool) (z : Fin 512) :
    agree 10 (evolve (join 1 25 (join 1 24 (pre a c) q.toNat) z.val) 12)
      (payload a c q)=true := by
  cases a <;> cases c <;> cases q <;> decide +revert +kernel

private theorem packed (r : Nat) (h : ∀ j : Int, 0≤j → x j=r.testBit j.toNat)
    (s : Nat) (lo : 0≤j) : frame x s j=(evolve r s).testBit j.toNat := by
  induction s generalizing r x with
  | zero => rw [Ruler.origin,evolve,h _ lo]
  | succ s ih =>
    rw [evolve,show s+1=1+s by omega,Ruler.add]
    apply ih
    intro i hi
    rw [Rotor.tick,h _ hi,h _ (by omega),h _ (by omega),update,
      Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show (i+1).toNat=i.toNat+1 by omega,show (i+2).toNat=i.toNat+2 by omega,
      Nat.add_comm 1 i.toNat,show 2*1+i.toNat=i.toNat+2 by omega]

private theorem cycleReturn (a c : Bool) (y : Row) : Returns (base a c y) 0 1024 := by
  intro i hi
  have h (k : Int) (lo : 0≤k) : base a c y k=(code a c).testBit k.toNat :=
    if_neg (by omega)
  rw [packed _ h _ hi,(cycle _ _).1,h _ hi]

theorem restore (a c : Bool) (y : Row) (d : period w ∣ s) (lo : -(w:Int)≤j) :
    frame (base a c y) s j=base a c y j := by
  have r := (density (cycleReturn a c y) (by decide) (w/3)).deep (w%3)
  obtain ⟨k,hk⟩ := d
  rw [hk,period,Arrival.scale,← Nat.mul_assoc]
  simpa only [Nat.add_zero,Ruler.origin] using r.repeatAt k 0 j (by omega)

private theorem vacant (a c : Bool) (y : Row) (s : Nat) (lo : 21≤j) :
    frame (base a c y) s j=false := by
  induction s generalizing j with
  | zero =>
    rw [Ruler.origin,base,if_neg (by omega)]
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le
      (show code a c < 2^21 by decide +revert +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
  | succ s ih =>
    rw [Ruler.add,Rotor.tick,ih lo,ih (by omega),ih (by omega)]
    rfl

theorem Ready.before (h : Ready x w t a c y) (lo : -(w:Int)≤j)
    (hi : j+2*s<2*t) : frame x s j=frame (base a c y) s j :=
  light_cone (fun k hk e => h k (by omega) (by omega))

theorem Ready.early (h : Ready x w t a c y) (e : j+2*s<2*t)
    (lo : -(w:Int)≤j) (d : period w ∣ s) : frame x s j=base a c y j :=
  (h.before lo e).trans (restore _ _ _ d lo)

theorem Ready.edge (h : Ready x w t a c y) (lo : 21≤j) (e : j+2*s=2*t) :
    frame x s j=x (2*t) := by
  induction s generalizing j with
  | zero => rw [Ruler.origin,show j=2*t by omega]
  | succ s ih =>
    rw [Ruler.add,Rotor.tick,h.before (by omega) (by omega),vacant a c y s lo,
        h.before (by omega) (by omega),vacant (j:=j+1) a c y s (by omega),ih (j:=j+2) (by omega) (by omega)]
    simp

private theorem Ready.front (h : Ready x w t a c y) (pos : 0<t) (d : period w ∣ t) :
    Has (frame x (t-12)) 0 24 (pre a c) := by
  have f : 1024 ∣ t := Nat.dvd_trans (Nat.dvd_mul_right _ _) d
  obtain ⟨k,hk⟩ := f
  cases k with
  | zero => omega
  | succ k =>
    have top (i : Int) (lo : 0≤i) : base a c y i=(code a c).testBit i.toNat :=
      if_neg (by omega)
    intro i hi
    rw [h.before (by omega) (by omega),show t-12=1024*k+1012 by omega,
      (cycleReturn a c y).repeatAt k 1012 _ (by omega),
      packed _ top _ (by omega),(cycle _ _).2,show ((0:Int)+i).toNat=i by omega]

private theorem Ready.hit (h : Ready x w t a c y) (pos : 0<t) (d : period w ∣ t) :
    Has (frame x t) 0 10 (payload a c (x (2*t))) := by
  have len := duration pos d
  let u := frame x (t-12)
  let q := x (2*t)
  have b : Has u 24 1 q.toNat := by
    intro i hi
    rw [show i=0 by omega]
    change q.toNat.testBit 0=frame x (t-12) 24
    rw [h.edge (by decide) (by omega)]
    change q.toNat.testBit 0=q
    cases q <;> decide
  let z := Center.Reverse.word u 25 9
  have hz : z<512 := Center.Reverse.short ..
  have v : Has u 25 9 z := fun _ hi => Center.word_bit _ _ hi
  have r := (((h.front pos d).append b).append v).after (m:=10) 12 (by decide)
  have f := r.replace (Nat.le_refl _) (tab a c q ⟨z,hz⟩)
  intro i hi
  have e : frame x t=frame u 12 := by
    rw [show u=frame x (t-12) by rfl,← Ruler.add,show t-12+12=t by omega]
  rw [e,frame,show (0:Int)+i+↑(12:Nat)=0+↑(12:Nat)+i by omega]
  exact f i hi

theorem Ready.send (h : Ready x w t a c y) (pos : 0<t) (d : period w ∣ t) :
    Pins (frame x t) w y ∧ frame x t 0=(a ^^ (x (2*t) && !c)) ∧
    frame x t 1=true ∧ frame x t 2=x (2*t) ∧ frame x t 3=c ∧ frame x t 4=true ∧
    frame x t 8=x (2*t) ∧ frame x t 9=true := by
  have f := h.hit pos d
  have table (a c q : Bool) :
      let v := payload a c q
      v.testBit 0=(a ^^ (q && !c)) ∧ v.testBit 1=true ∧ v.testBit 2=q ∧
      v.testBit 3=c ∧ v.testBit 4=true ∧ v.testBit 8=q ∧ v.testBit 9=true :=
    by decide +revert +kernel
  obtain ⟨a0,a1,a2,a3,a4,a8,a9⟩ := table a c (x (2*t))
  exact ⟨fun _ lo hi => (h.early (by omega) lo d).trans (if_pos hi),
    (f 0 (by decide)).symm.trans a0,(f 1 (by decide)).symm.trans a1,
    (f 2 (by decide)).symm.trans a2,(f 3 (by decide)).symm.trans a3,
    (f 4 (by decide)).symm.trans a4,(f 8 (by decide)).symm.trans a8,
    (f 9 (by decide)).symm.trans a9⟩

end Rule30.Two.Feedback.Five.Toffoli
