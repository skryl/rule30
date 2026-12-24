import Rule30.CouplerStripeSelectBankCascadeTimes

/-! The net update is the XOR of physical pulses in the
interval between variable arrivals. The same identity holds for
the physical departures. A differing XOR requires a differing pulse. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)

attribute [local irreducible] Carrier.ray first leave index

def pulses (x : Row) (j u : Nat) : Nat → Bool
  | 0 => false
  | d+1 => pulses x j u d ^^ Relay.feed x (u+d) j

variable {x : Row} {s t n u v j d p : Nat}

theorem sum (a : Source x s j p) (l : s≤u) (d : Nat) :
    pulses x j u d=(ray x u j ^^ ray x (u+d) j) := by
  induction d with
  | zero => exact (Bool.xor_self _).symm
  | succ d ih =>
    rw [pulses,ih,Relay.toggled a (by omega),Bool.xor_assoc,←Bool.xor_assoc
      (ray x (u+d) _),Bool.xor_self,Bool.false_xor,Nat.add_assoc]

theorem detect (a : pulses x j u d≠pulses x j v d) :
    ∃i,i<d ∧ Relay.feed x (u+i) j≠Relay.feed x (v+i) j := by
  induction d with
  | zero => exact False.elim (a rfl)
  | succ d ih =>
    by_cases h : Relay.feed x (u+d) j=Relay.feed x (v+d) j
    · have c : pulses x j u d≠pulses x j v d := by
        intro e
        apply a
        rw [pulses,pulses,e,h]
      obtain ⟨i,l,e⟩ := ih c
      exact ⟨i,by omega,e⟩
    exact ⟨d,by omega,h⟩

theorem contactSum (h : Loaded x s) (l : settledAt x s (n+1)≤t) :
    pulses x (index x s (n+1)) (arrive x s t n) (duration x s t n)=
      delta (atArrival x s n) t := by
  rw [sum (engine h _) (received h l),duration,Nat.add_sub_of_le (monotone h t n)]
  rfl

theorem commandSum (h : Loaded x s) (l : settledAt x s n≤t) :
    pulses x (index x s n) (leave x s t n) (leave x s (t+4) n-leave x s t n)=
      delta (outgoing x s n) t := by
  have a := late h t n
  rw [sum (engine h _) (by unfold settledAt at l;omega),
    Nat.add_sub_of_le (advance h (Nat.le_add_right t 4) n)]
  rfl

theorem differentPulse (h : Loaded x s) (l : settledAt x s (n+1)≤t)
    (e : delta (atArrival x s n) t≠delta (atArrival x s n) (t+interval n)) :
    ∃i,i<duration x s t n ∧
      Relay.feed x (arrive x s t n+i) (index x s (n+1))≠
      Relay.feed x (arrive x s t n+interval n+i) (index x s (n+1)) := by
  have a := enough h l (Nat.le_succ n)
  apply detect
  rw [←arriveShift h a,contactSum h l,←durationShift h a,contactSum h (by omega)]
  exact e

end Rule30.WriteChain.Select.Bank.Cascade
