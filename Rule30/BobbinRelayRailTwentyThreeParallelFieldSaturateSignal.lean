import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturateArithmetic

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The terminal read can be scheduled without evaluating the count.
Stop at the first high contact, then sample the response six ticks
later and three sites east. A diagnostic copy with just that contact
set low has the opposite response.
-/

namespace Field.Saturate.Arithmetic
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def date (k j : Nat) := 540*k+(210+12*j)
def place (k j : Nat) : Int := -99-260*↑k+12*↑j
def contact (x : Row) (k j : Nat) := Rule30.run x (date k j) (place k j)
def response (x : Row) (k j : Nat) := Rule30.run x (date k j+6) (place k j+3)
def First (x : Row) (k j : Nat) := contact x k j=true ∧ ∀r<j,contact x k r=false
def changed (x : Row) (k j : Nat) :=
  Rule30.run (Rec.trial x (date k j) (place k j) false) 6 (place k j+3)

variable (a b : Bits) (f : Meter.Program) (c : Bool)
variable (k : Nat) (q : Phase4) (v : Bool) (s : Tape)

theorem bound : Meter.value a b f c k≤k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Meter.value]
    cases f k <;> cases out c a b k <;> simp [update] <;> omega

theorem pin (h : Meter.Safe a b f c k) (j : Nat) (l : j≤Meter.value a b f c k) :
    contact (row (input a b f c k q v s)) k j=(j==Meter.value a b f c k) := by
  obtain ⟨u,r⟩ := arrived a b f c k q v s h
  obtain ⟨p,g⟩ := active (by omega) u r (armed k q v s) l
  have z := p.contact g.opened
  rw [contact,show place k j=↑(date k j)-↑(16+800*k+293:Nat) by unfold place date;omega]
  change Machine.sample _ _ _=_
  rw [Machine.ordinary,date,show 210+12*j=204+12*j+6 by omega,steps_add,steps_add,z]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

theorem first (h : Meter.Safe a b f c k) (j : Nat) :
    First (row (input a b f c k q v s)) k j ↔ j=Meter.value a b f c k := by
  constructor
  · rintro ⟨u,r⟩
    by_cases l : j≤Meter.value a b f c k
    · rw [pin a b f c k q v s h _ l,beq_iff_eq] at u
      exact u
    have e := r (Meter.value a b f c k) (by omega)
    rw [pin a b f c k q v s h _ (Nat.le_refl _),beq_self_eq_true] at e
    contradiction
  rintro rfl
  constructor
  · rw [pin a b f c k q v s h _ (Nat.le_refl _),beq_self_eq_true]
  intro r l
  rw [pin a b f c k q v s h _ (by omega)]
  simp [show r≠Meter.value a b f c k by omega]

theorem answer (h : Meter.Safe a b f c k) (j : Nat)
    (u : First (row (input a b f c k q v s)) k j) :
    j≤k ∧ response (row (input a b f c k q v s)) k j=(v ^^ ((k+j)%4==(q.val+2)%4)) := by
  rw [(first a b f c k q v s h j).mp u]
  refine ⟨bound a b f c k,?_⟩
  have t (j : Nat) : date k j+6=540*k+(216+12*j) := by unfold date;omega
  have p (j : Nat) : place k j+3= -96-260*↑k+12*↑j := by unfold place;omega
  rw [response,t,p,run a b f c k q v s h]

theorem control (h : Meter.Safe a b f c k) (j : Nat)
    (p : First (row (input a b f c k q v s)) k j) :
    let x := row (input a b f c k q v s)
    changed x k j=(!response x k j) := by
  have e := (first a b f c k q v s h j).mp p
  obtain ⟨u,r⟩ := arrived a b f c k q v s h
  obtain ⟨o,m⟩ := active (by omega) u r (armed k q v s) (Nat.le_of_eq e)
  rw [←e,Nat.sub_self] at o
  have z := o.intervene (by omega) m
  dsimp only at z ⊢
  rw [←steps_add,←steps_add,show 540*k+(204+12*j+6)=date k j by unfold date;omega] at z
  have w := Rec.placed (input a b f c k q v s) (16+800*k+293) (date k j) false
    (date k j+6) (16+800*k+296) (by omega)
  rw [show date k j+6-date k j=6 by omega,Rec.edited,run_eq,run_eq,
    show ↑(date k j)-↑(16+800*k+293:Nat)=place k j by unfold place date;omega,
    show ↑(date k j+6:Nat)-↑(16+800*k+296:Nat)=place k j+3 by unfold place date;omega] at w
  rw [(answer a b f c k q v s h j p).2]
  have t : ((phase (phase (phase q (45*k)) 17) j).val==1)=((k+j)%4==(q.val+2)%4) := by
    apply Bool.eq_iff_iff.mpr
    simp only [phase,beq_iff_eq]
    omega
  rw [t] at z
  exact w.symm.trans z

end Field.Saturate.Arithmetic

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
