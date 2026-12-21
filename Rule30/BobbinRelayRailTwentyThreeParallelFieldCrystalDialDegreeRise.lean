import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialDegree

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A computed bit can accept a fresh downstream literal at any date.
The change in the highest mixed coefficient across the next two rows
is exactly the coefficient at the input. At least one row therefore
carries the new product term.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Degree

variable {aD : Tape → Tape}

theorem current (h : literal aD j (r+1)) (t : Nat) (x : Tape) :
    sample aD t r (RingScan.replace x j false)=sample aD t r x := by
  have eq : RingScan.replace x j (x j)=x := by
    funext i
    by_cases h : i=j <;> simp [RingScan.replace,h]
  cases g : x j
  · rw [g] at eq;rw [eq]
  rw [g] at eq
  have e := (h x).1
  rw [eq] at e
  rw [sample,sample,equation,equation]
  exact fillLocalMany e _ _ (by omega)

def coeff (a : Tape → Tape) (j t r : Nat) := parity j (sample a t r) empty

theorem rule (h : literal aD j (r+1)) (d : 0<j) (t : Nat) :
    (coeff aD (j+1) (t+1) (r+2) ^^ coeff aD (j+1) t (r+2))=coeff aD j t r := by
  rw [coeff,coeff,coeff,←sum,parity]
  have e :
    (fun x => (sample aD (t+1) (r+2) (RingScan.replace x j false) ^^
        sample aD t (r+2) (RingScan.replace x j false)) ^^
      (sample aD (t+1) (r+2) (RingScan.replace x j true) ^^
        sample aD t (r+2) (RingScan.replace x j true))) =
    (fun x => !sample aD t r x) := by
    funext x
    exact (influence h t x).trans (congrArg Bool.not (current h t x))
  rw [e,neg j d]

theorem rise (h : literal aD j (r+1)) (d : 0<j) (f : coeff aD j t r=true) :
    ∃w, t≤w ∧ w≤t+1 ∧ coeff aD (j+1) w (r+2)=true := by
  have g := rule h d t
  rw [f] at g
  by_cases e : coeff aD (j+1) t (r+2)=true
  · exact ⟨t,by omega,by omega,e⟩
  rw [Bool.eq_false_iff.mpr e,Bool.xor_false] at g
  exact ⟨t+1,by omega,by omega,g⟩

theorem extend (h : ∀i<m,literal aD (j+i) (r+2*i+1)) (d : 0<j) (f : coeff aD j t r=true) :
    ∃w, t≤w ∧ w≤t+m ∧ coeff aD (j+m) w (r+2*m)=true := by
  induction m with
  | zero => exact ⟨t,by omega,by omega,f⟩
  | succ m ih =>
    obtain ⟨v,l,u,e⟩ := ih (fun i a=>h i (by omega))
    obtain ⟨w,s,q,z⟩ := rise (h m (by omega)) (by omega) e
    exact ⟨w,by omega,by omega,by rw [Nat.mul_succ,←Nat.add_assoc];exact z⟩

end Degree

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
