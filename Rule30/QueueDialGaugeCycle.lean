import Rule30.QueueDialGaugeRead

/-! Read one order bit, then commit the two width updates. Between commands neither timing offsets nor scanned coordinates are retained. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def move (h r : Nat) (x : Row) (rule : Word) (t h' r' : Nat) :=
  h≠r ∧ ∃b u d,pop h x b u ∧ push r (if b then rule else []) d r' ∧ t=u+d ∧ h'=grow h

theorem distinct (j : Nat) (v : Word) : 2^j≠(2:Nat)^(j+3*v.length) ↔ v≠[] := by
  cases v with
  | nil => simp
  | cons b v =>
    have g : (2:Nat)^j<2^(j+3*(b::v).length) := by
      have l : (2:Nat)^(j+1)≤2^(j+3*(b::v).length) :=
        Nat.pow_le_pow_right (by decide) (by simp;omega)
      have := Nat.two_pow_pos j
      rw [Nat.pow_succ] at l;omega
    exact iff_of_true (Nat.ne_of_lt g) (by simp)

theorem extended (j : Nat) (v s : Word) (t r : Nat) :
    push (2^(j+3*v.length)) s t r ↔
      release j v+t=release j (v++s) ∧ r=2^(j+3*(v++s).length) := by
  rw [pushed,List.length_append,Nat.mul_add 3,←Nat.add_assoc]
  apply and_congr_left
  intro _
  rw [release,release,Queue.append,Nat.add_right_comm (body v),Nat.mul_add (2^j) (body v+2),
    Nat.pow_add _ j,←Nat.mul_assoc]
  exact (Nat.add_left_cancel_iff ..).symm

theorem gap (j : Nat) (b : Bool) (v : Word) :
    release j (b::v)+2^j*(10-2*b.toNat)=release (j+3) v := by
  rw [release,body,release,Nat.pow_add _ j 3,show 2^3=8 from rfl,Nat.mul_assoc,←Nat.mul_add]
  congr 1;cases b <;> simp <;> omega

variable (p : CTS.Program) (w : Word) (j : Nat) (l : Bearing.level p w≤j)
include l

theorem decides (b : Bool) (v : Word) (c : Bool) :
    read (2^j) ((unitClock p w).row (release j (b::v))) c ↔ c=b := by
  have f := Cursor.starts p w
  have h : 0<j := by omega
  cases j with
  | zero => omega
  | succ k => exact decision p w _ l b v c

theorem moved (n : Nat) (b : Bool) (v : Word) (t h r : Nat) :
    let a := release j (b::v)
    let x := (unitClock p w).row a
    let y := v++production p (3*n) b
    move (2^j) (2^(j+3*(b::v).length)) x (p.rules (Cursor.slot p n)) t h r ↔
      a+t=release (j+3) y ∧ h=2^(j+3) ∧ r=2^(j+3+3*y.length) := by
  intro a x y
  let u := 2^j*(10-2*b.toNat)
  have f : a+u=release (j+3) v := gap j b v
  have k : grow (2^j)=2^(j+3) := by rw [growth,Nat.pow_add _ j 3]
  rw [move,Cursor.position]
  constructor
  · rintro ⟨_,c,s,d,g,m,rfl,rfl⟩
    obtain ⟨z,e⟩ := (chosen ..).mp g
    have n' := (decides p w j l b v c).mp z
    rw [n'] at m e
    rw [show j+3*(b::v).length=j+3+3*v.length by rw [List.length_cons];omega] at m
    have u' := (extended (j+3) v _ _ _).mp m
    rw [←Nat.add_assoc,e,show a+2^j*(10-2*b.toNat)=_ from f]
    exact ⟨u'.1,k,u'.2⟩
  rintro ⟨g,h',e⟩
  let d := 2^(j+3+3*v.length)*body (production p (3*n) b)
  have u' : push (2^(j+3+3*v.length)) (production p (3*n) b) d r := by
    rw [pushed]
    exact ⟨rfl,by rw [e];unfold y;simp only [List.length_append,Nat.mul_add 3,Nat.add_assoc]⟩
  have z : release (j+3) v+d=release (j+3) y := ((extended _ v _ _ _).mp u').1
  exact ⟨(distinct ..).mpr (by simp),b,u,d,(chosen ..).mpr ⟨(decides p w j l b v b).mpr rfl,rfl⟩,
    by rw [show j+3*(b::v).length=j+3+3*v.length by rw [List.length_cons];omega];exact u',
    by omega,h'.trans k.symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
