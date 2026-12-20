import Rule30.GridRevisitVisitDispatchKeep

/-!
A raw carry operation on the finite board. The two original digits can both be sampled before the controlled second output. One trial changes exactly the launcher argument and retains both operand reads.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Dispatch

open Logic (bit point)
variable {a i k : Nat} {s : Bool}

def source (i a : Nat) := row (input i a 3 true)

theorem physical (h : a+17+i=sum s k) :
    let u := source i a
    let n := port i
    let t := time i
    let v := k+(!s).toNat
    bit u n (t+10) 13=s ∧ bit u n (t+20) 31=(!s) ∧
    bit u n (t+20) 33=odd k ∧ bit u n (t+21) 35=odd (k/2) ∧
    bit u n (t+20) 34=(!odd v) ∧ bit u n (t+22) 35=(!odd (v/2)) ∧
    bit u n (t+23) 35=odd (v/2) ∧ bit u n (t+23) 31=s := by
  dsimp only [source]
  have p := prepare h
  obtain ⟨r,b,d⟩ := p.read
  obtain ⟨u,_,_,v,w⟩ := p.carry
  obtain ⟨j,l⟩ := arithmetic k s
  simp only [Logic.value,j,l,Bool.not_not]
  rw [show time i+20=time i+10+10 from rfl,show time i+21=time i+10+11 from rfl,
    show time i+22=time i+10+12 from rfl,show time i+23=time i+10+13 from rfl]
  simp only [steps_add _ (time i+10)]
  exact ⟨p.1,r,b,d,u,v,w,p.selector⟩

def afterTrial (i a j r : Nat) :=
  Rule30.run (Logic.trial (source i a) (port i) (time i+10) 13) j
    (point (port i) (time i+10+j) r)

theorem trial_eq (h : a+17+i=sum s k) (j r : Nat) :
    afterTrial i a j r=steps
      (RingScan.replace (steps (input i a 3 true) (time i+10)) (port i+13) (!s)) j
      (port i+r) := by
  let x := input i a 3 true
  let n := port i
  let t := time i+10
  have e := Rec.placed x (n+13) t (!s) (t+j) (n+r) (by omega)
  rw [show t+j-t=j by omega,Rec.edited,run_eq,run_eq] at e
  rw [afterTrial,Logic.trial,(physical h).1]
  exact e.symm

theorem trial (h : a+17+i=sum s k) :
    afterTrial i a 10 33=odd k ∧ afterTrial i a 11 35=odd (k/2) ∧
    afterTrial i a 13 35=(odd (k/2) ^^ (!s && !odd k)) := by
  rw [trial_eq h,trial_eq h,trial_eq h]
  exact (prepare h).edited

theorem changed (h : a+17+i=sum false k) :
    afterTrial i a 13 35=(!bit (source i a) (port i) (time i+23) 35) := by
  have e := (physical h).2.2.2.2.2.2.1
  rw [(trial h).2.2,e,(arithmetic k false).2]
  cases odd k <;> cases odd (k/2) <;> rfl

end Dispatch

end Rule30.Grid.Revisit.Visit
