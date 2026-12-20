import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestReuse
import Rule30.ZeroReturn

/-!
For either value an unarmed exit leaves a persistent defect in the
28-period background. The low and high cases are witnessed on rays
15 and 22 respectively. The four-tick clock at 15 seeds the general
return map on the same ordinary row.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
open ZeroReturn (Defect)
open Rule30.Transit.West
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

def discrepancy (b : Bool) : Int := if b then 22 else 15
def phaseBit (b : Bool) (r : Nat) := ray Carrier.background (r%4) 15 ^^ (!b)
def originClock (t : Nat) (b : Bool) : ZeroReturn.State :=
  ⟨15,t,4,by decide,⟨phaseBit b,by intro r;simp [phaseBit]⟩⟩

variable {x : Row} {t : Nat} {b : Bool}

theorem Released.prior (h : Released x t b) {s : Nat} (l : t≤s) (j : Int) (p : j≤14) :
    ray x s j=ray Carrier.background (s%4) j := by
  have z := h.held.prior.after (s-t) j p
  rw [←Carrier.add,←Carrier.add,Nat.add_sub_of_le l,reduce s] at z
  exact z

theorem Released.clocked (h : Released x t b) : (originClock t b).Ready x := by
  have sep (s : Nat) : ray Carrier.background (s%4) 14=false :=
    (by decide +kernel : ∀k:Fin 4,ray Carrier.background k.val 14=false) ⟨s%4,by omega⟩
  have low (s : Nat) (l : t≤s) : ray x s 14=false := (h.prior l 14 (by decide)).trans (sep s)
  have eq (u : Nat) : ray x (t+u) 15=(ray Carrier.background (t+u) 15 ^^ (!b)) := by
    induction u with
    | zero =>
      rw [Nat.add_zero,h.held.value,reduce,show (Gates.phase t).val=3 from h.phase]
      cases b <;> decide +kernel
    | succ u ih =>
      have west (j : Int) (l : j≤14) : ray x (t+u) j=ray Carrier.background (t+u) j := by
        rw [reduce]
        exact h.prior (by omega) j l
      rw [←Nat.add_assoc,Carrier.advance,Carrier.advance,west _ (by decide),
        show (15:Int)-1=14 by decide,low _ (by omega),←west 14 (by decide),
        low _ (by omega),ih]
      simp [localRule,Bool.xor_assoc]
  refine ⟨fun s l=>low s l,?_⟩
  intro s l
  change ray x s 15=phaseBit b s
  have a := eq (s-t)
  rwa [Nat.add_sub_of_le (show t≤s from l),reduce s] at a

theorem Fan.defect (h : Fan x t false b) : Defect x (discrepancy b) 28 := by
  intro k l s
  let j := discrepancy b
  let n := t+(12+4*s)
  have q : j≤22 := by cases b <;> decide
  have e : ray x n j=false := by
    have v := h.both s
    cases b
    · exact v.1
    · exact v.2
  have f : ray x n (j-↑(k*28:Nat))=true := by
    have v := h.main.phase
    rw [h.main.prior (by unfold n;omega) _ (by omega),
      show n%4=3 by unfold n;omega,Carrier.periodic 3 _ j (by omega)]
    cases b <;> decide +kernel
  exact ⟨n,by unfold n;omega,by rw [show discrepancy b=j by rfl,e,f];decide⟩

theorem Fan.grows (h : Fan x t false b) (m : Nat) :
    ∃k,∀n,k≤n → m<((originClock t b).rounds x n).width := h.main.clocked.grows h.defect m

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
