import Rule30.CouplerStripeQuartetResult

/-! At a register, one write every tick on two consecutive
physical memory cells C,D. Whenever C is clear, exactly one of
the two cells changes. If C rises, the next update clears it. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)

abbrev Pair := Bool × Bool

def step (z : Pair) (b : Bool) : Pair :=
  (b && !z.1, (!b) ^^ (z.1 || z.2))

def memory (x : Row) (j : Int) (t : Nat) : Pair :=
  (ray x (t+1) (j+3),ray x (t+1) (j+4))

def address (x : Row) (j : Int) (t : Nat) := ray x t j

def Visit (x : Row) (j : Int) (t : Nat) (b d : Bool) :=
  address x j t=b ∧ memory x j t=(false,d) ∧
    memory x j (t+1)=(b,d ^^ (!b))

theorem live (a c d : Bool) :
    (localRule true (!a) c,localRule (!a) c d)=step (c,d) a := by
  decide +revert +kernel

variable {x : Row} {j : Int} {s P t : Nat}

theorem update (h : Source x s j P) (l : s≤t) :
    memory x j (t+1)=step (memory x j t) (address x j t) := by
  rw [memory,memory,Carrier.advance x (t+1) (j+3),Carrier.advance x (t+1) (j+4),
    show j+3-2=j+1 by omega,show j+3-1=j+2 by omega,
    show j+4-2=j+2 by omega,show j+4-1=j+3 by omega,h.read l,h.stays (by omega),live]
  rfl

theorem attempt (h : Source x s j P) (l : s≤t) (b d : Bool)
    (e : address x j t=b ∧ memory x j t=(false,d)) :
    Visit x j t b d := by
  refine ⟨e.1,e.2,?_⟩
  rw [update h l,e.2,e.1,step,Bool.xor_comm]
  simp

theorem rearm (h : Source x s j P) (l : s≤t) :
    ∃u,t≤u ∧ u≤t+1 ∧ Visit x j u (address x j u) (memory x j u).2 := by
  by_cases e : (memory x j t).1=false
  · exact ⟨t,by omega,by omega,attempt h l _ _ ⟨rfl,Prod.ext e rfl⟩⟩
  refine ⟨t+1,by omega,by omega,attempt h (by omega) _ _ ⟨rfl,Prod.ext ?_ rfl⟩⟩
  rw [update h l,step]
  simp [e]

theorem changed {b d : Bool} (v : Visit x j t b d) :
    (ray x (t+2) (j+3) ^^ ray x (t+1) (j+3))=b ∧
    (ray x (t+2) (j+4) ^^ ray x (t+1) (j+4))=(!b) := by
  change ((memory x j (t+1)).1 ^^ (memory x j t).1)=b ∧
    ((memory x j (t+1)).2 ^^ (memory x j t).2)=(!b)
  rw [v.2.1,v.2.2]
  cases d <;> cases b <;> decide

theorem use {b d : Bool} (v : Visit x j t b d) :
    ray x (t+3) (j+5)=
      (b ^^ ((d ^^ (!b)) || ray x (t+2) (j+5))) := by
  have a := congrArg Prod.fst v.2.2
  have e := congrArg Prod.snd v.2.2
  rw [show t+3=t+2+1 by omega,Carrier.advance,show j+5-2=j+3 by omega,
    show j+5-1=j+4 by omega,show ray x (t+2) (j+3)=b from a,
    show ray x (t+2) (j+4)=(d ^^ (!b)) from e]
  rfl

end Rule30.WriteChain.Select.Bank
