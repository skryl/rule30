import Rule30.TrackSpoolSpindleAxleDialMeterFoldRun

/-!
A stronger certificate for the normalizer. The two rays driving
its western half-line follow one fixed 96-tick phase through every
tick strictly before the common output date, for both inputs.
This statement imposes no conditions on the western data.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
open Ruler (frame)
open Packet (Has trit agree evolve)
open Weighted (chunk seam)
open Zero (Pending)
set_option maxHeartbeats 2100000
set_option maxRecDepth 7200

def a := 0x9a59eaa6154b51a2f3e52d2a
def b := 0x55651ae51accd1530a152b3f
def clock (t : Nat) := (a.testBit (t%96)).toNat+2*(b.testBit (t%96)).toNat
def layer : Nat → Nat
  | 0 => mask
  | i+1 => evolve (Plan.Packed.join 1 120 (layer i) (seam 0)) 12 % (2^120)
def stock (i : Nat) := Plan.Packed.join 1 120 (layer i) (seam 0)
def front (v : Bool) := Plan.Packed.join 1 144 (stock v.toNat) (trit.state 2)
def At (x : Row) (j : Int) (n : Nat) (v : Bool) :=
  Has x (j-144) 120 mask ∧ Pending x j (wait n v) true

theorem returns : layer 8=mask := by decide +kernel
theorem clear : ∀k : Fin 96,
    agree 2 (evolve (stock (k.val/12)) (k.val%12)) (clock k.val)=true := by decide +kernel
theorem flight : ∀v : Bool,∀k : Fin 102,k.val<3*travel v →
    let u := chunk 160 (front v) (k.val/3)
    2+2*(k.val%3)≤u.1 ∧
    agree 2 (evolve u.2 (k.val%3)) (clock (12*v.toNat+k.val))=true := by decide +kernel
theorem contact : ∀v : Bool,let u := chunk 160 (front v) (travel v)
    16≤u.1 ∧ agree 16 u.2 (word v)=true := by decide +kernel

variable {x : Row} {j : Int} {v : Bool} {n k : Nat}

theorem At.bank (h : At x j n v) (l : 12*k≤wait n v) :
    Has (frame x (12*k)) (j-144) 144 (stock k) := by
  induction k with
  | zero =>
    have a := h.2.1 0 l
    rw [Nat.mul_zero,Ruler.origin] at a ⊢
    exact h.1.append (by rw [show j-144+↑(120:Nat)=j-24 by omega];exact a)
  | succ k ih =>
    have u := Dial.advance (b:=120) (ih (by omega)) 12 (by decide)
    have d : Has (frame x (12*(k+1))) (j-144) 120 (layer (k+1)) := by
      rw [Nat.mul_succ,Ruler.add,layer]
      intro i r
      rw [Nat.testBit_mod_two_pow]
      simp only [r,decide_true,Bool.true_and]
      exact u i r
    exact d.append (by rw [show j-144+↑(120:Nat)=j-24 by omega];exact h.2.1 _ l)

theorem At.next (h : At x j (n+1) v) : At (frame x 96) j n v := by
  have a := h.bank (k:=8) (by unfold wait;omega)
  rw [stock,returns] at a
  have u := h.2
  rw [show wait (n+1) v=96+wait n v by unfold wait;omega] at u
  exact ⟨(Has.split (n:=120) (m:=24) a).1,u.wait (by decide)⟩

theorem At.enter (h : At x j 0 v) :
    Has (frame x (12*v.toNat)) (j-144) 160 (front v) := by
  have u := h.2.2
  rw [show wait 0 v=12*v.toNat by unfold wait;omega] at u
  exact (h.bank (k:=v.toNat) (by unfold wait;omega)).append
    (by rw [show j-144+↑(144:Nat)=j by omega];exact u)

theorem At.stable (h : At x j n v) (l : k<96) (f : k<wait n v) :
    Has (frame x k) (j-144) 2 (clock k) := by
  have z := Dial.advance (b:=2) (h.bank (k:=k/12) (by omega)) (k%12) (by omega)
  rw [←Ruler.add,show 12*(k/12)+k%12=k by omega] at z
  exact z.replace (Nat.le_refl _) (clear ⟨k,l⟩)

theorem At.touch (h : At x j 0 v) (l : k<102) : Has (frame x k) (j-144) 2 (clock k) := by
  by_cases t : k<12*v.toNat
  · exact h.stable (by cases v <;> simp at t <;> omega) (by unfold wait;omega)
  let r := k-12*v.toNat
  have z : r<3*travel v := by unfold r;cases v <;> simp [travel] at * <;> omega
  obtain ⟨f,g⟩ := flight v ⟨r,by unfold r;omega⟩ z
  have a := Dial.advance (b:=2) (clip h.enter (r/3) (by dsimp at f;omega)) (r%3) f
  have u := a.replace (Nat.le_refl _) g
  dsimp only at u
  rw [←Ruler.add,←Ruler.add,show 12*v.toNat+(3*(r/3)+r%3)=k by unfold r;omega,
    show 12*v.toNat+r=k by unfold r;omega] at u
  exact u

theorem At.drive (h : At x j n v) (l : k<poll n) : Has (frame x k) (j-144) 2 (clock k) := by
  induction n generalizing k x with
  | zero => exact h.touch l
  | succ n ih =>
    by_cases a : k<96
    · exact h.stable a (by unfold wait;omega)
    have u := ih h.next (k:=k-96) (by unfold poll at *;omega)
    rw [←Ruler.add,show 96+(k-96)=k by omega,clock,show (k-96)%96=k%96 by omega] at u
    exact u

theorem At.output (h : At x j n v) : Has (frame x (poll n)) (j-144) 16 (word v) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨l,c⟩ := contact v
    have u := (clip h.enter (travel v) (by omega)).replace l c
    rw [←Ruler.add,show 12*v.toNat+3*travel v=poll 0 by cases v <;> rfl] at u
    exact u
  | succ n ih =>
    rw [show poll (n+1)=96+poll n by unfold poll;omega,Ruler.add]
    exact ih h.next

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
