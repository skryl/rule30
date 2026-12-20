import Rule30.GridRevisitClockRailBeatExterior

/-!
The release carries a bit at site +4. A conditional arithmetic
instruction before the coupler turns that bit into a direct probe
of the second least significant bit of the previous result. A
different readout uses the timestamp as well to recover all digits.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat.Meter
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8200

open Parity (Op Safe value even)
variable {v : List Op} {a : Bool} {t : Nat}

def First (y : Row) (t : Nat) := sees y t ∧ ∀j<t,¬sees y j
def atPort (y : Row) (b : Bool) := ∃t, First y t ∧ Rule30.run y t 4=b

theorem exactDate (h : Safe a.toNat v) : First (load v a) t ↔ t=date (align v) a := by
  have e := first (safety h)
  refine ⟨fun f => ?_,fun r => r.symm ▸ e⟩
  by_cases q:t<date (align v) a
  · exact False.elim (e.2 _ q f.1)
  by_cases l:date (align v) a<t
  · exact False.elim (f.2 _ l e.1)
  omega

theorem dataPort (h : Safe a.toNat v) (b : Bool) :
    atPort (load v a) b ↔ data (result v a/2) (even (result v a))=b := by
  have f := port (safety h)
  rw [unchanged] at f
  constructor
  · rintro ⟨t,g,e⟩
    rw [(exactDate h).mp g] at e
    exact f.symm.trans e
  intro e
  exact ⟨_,(exactDate h).mpr rfl,f.trans e⟩

def probe (v : List Op) := v++[Op.raiseOdd]

theorem second (h : Safe a.toNat v) :
    atPort (load (probe v) a) false ↔ result v a/2%2=1 := by
  have s : Safe a.toNat (probe v) := (Parity.safe_append _ _ _).mpr ⟨h,trivial,trivial⟩
  rw [dataPort s,result,probe,Parity.value_append]
  change data ((Op.raiseOdd.eval (result v a))/2) (even (Op.raiseOdd.eval (result v a)))=
    false ↔ _
  generalize result v a=q
  simp only [data,Op.eval,even,beq_iff_eq]
  have xx : ∀x y : Bool, (x ^^ y) = false ↔ (x = true ↔ y = true) := by decide
  simp only [xx,beq_iff_eq]
  split <;> omega

def decode (v : List Op) (t : Nat) (b : Bool) :=
  let i := (t-base (align v))/60
  2*i+(!(b ^^ (i%2==1))).toNat

theorem readout (h : Safe a.toNat v) (g : First (load v a) t) :
    decode v t (Rule30.run (load v a) t 4)=result v a := by
  rw [(exactDate h).mp g,load,port (safety h),decode,date,unchanged]
  have e : (base (align v)+60*(result v a/2)-base (align v))/60=result v a/2 := by omega
  rw [e,data,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  unfold even
  by_cases y : result v a%2=0
  · rw [beq_iff_eq.mpr y];simp;omega
  · rw [beq_eq_false_iff_ne.mpr y];simp;omega

end Rule30.Grid.Revisit.ClockRail.Beat.Meter
