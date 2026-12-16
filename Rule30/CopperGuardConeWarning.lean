import Rule30.CopperGuardConeHorizon
import Rule30.DoubleRelayBobbinTrackTimingPattern
import Rule30.Locality
/-!
The two identical Track warning tapes sit on unusually late
residues. Even unrestricted Rule 30 communication from a tap
intervention to a fixed station must respect this light-cone
delay. No assumptions about the receiver dynamics are made.
-/
namespace Rule30.Copper.GuardCone
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age elapsed)
open Queue.Flare.Focus.Path (state live)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

open DoubleRelay.Bobbin.Track.Timing (ten ten_body)

variable {c : Clock} {a i : Int} {d j n : Nat}

theorem West.warning (h : West c.x a d) (e : c.E+n=age j ten) (i : Int) :
    2049*↑(c.P*c.E+c.P*n)-2053*room c a d i≤2053*(spot c (j+1) n-i) := by
  have z := h.departure (c:=c) (j+1) n
  have f : c.P*c.E+c.P*n=c.P*2^j*2053 := by
    rw [←Nat.mul_add,e,age,ten_body,←Nat.mul_assoc]
  rw [Nat.pow_succ,←Nat.mul_assoc] at z
  unfold room at *
  omega

theorem West.warningDelay (h : West c.x a d) (e : c.E+n=age j ten)
    {x y : Row} {t : Nat} (l : ∀k<spot c (j+1) n,x k=y k)
    (q : run x t i≠run y t i) :
    2049*↑(c.P*c.E+c.P*n)≤2053*(room c a d i+↑t) := by
  have b : spot c (j+1) n≤i+↑t :=
    Int.le_of_not_gt (fun g => q (light_cone fun k _ r => l k (by omega)))
  have u := h.warning e i
  omega

theorem West.headDelay (h : West c.x a d) {v : Word}
    (e : c.E+n=age j (true::v)) {x y : Row} {t : Nat}
    (l : ∀k<spot c (j+1) n,x k=y k) (q : run x t i≠run y t i) :
    5*↑(c.P*c.E+c.P*n)≤9*(room c a d i+↑t) := by
  have b : spot c (j+1) n≤i+↑t :=
    Int.le_of_not_gt (fun g => q (light_cone fun k _ r => l k (by omega)))
  have u := h.carry (GuardCone.high e) i
  omega

theorem West.short (h : West c.x a d) (e : c.E+n=age j ten)
    {x y : Row} {t : Nat} (l : ∀k<spot c (j+1) n,x k=y k)
    (q : run x t i≠run y t i) (u : 2053*t≤2048*(c.P*n)) :
    j≤(2053*budget c a d i).log2 := by
  have v := h.warningDelay e l q
  have f : 2^j≤c.P*c.E+c.P*n := by
    rw [←Nat.mul_add,e,age]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.le_mul_of_pos_left _ c.positive)
  have w : 2^j≤2053*budget c a d i := by
    unfold budget
    omega
  exact (Nat.le_log2 (by have := Nat.two_pow_pos j;omega)).mpr w

end Rule30.Copper.GuardCone
