import Rule30.CouplerStripeSwitchArrivalToken

/-! Four representative settled strips cover all assignments
through the easternmost station site at the contact. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 4000000
open Carrier (ray Agree)
open Plan.Packed (pack pack_bit)
open Triple (code frame field)

def representative (p : Bool × Bool) : Input :=
  ⟨false,(!p.1 && !p.2),false,(!p.1 && p.2),false,(p.1 && !p.2)⟩

theorem same (m : Input) :
    (frame m 294)%2^152=(frame (representative (code m)) 294)%2^152 := by
  cases m
  decide +revert +kernel

theorem common (m : Input) :
    Agree 291 (ray (field m) 294) (ray (field (representative (code m))) 294) := by
  intro i l
  by_cases p : i≤139
  · rw [(Triple.given m).after _ _ p,(Triple.given _).after _ _ p]
  let j := (i-140).toNat
  have a := congrArg (fun n : Nat => n.testBit j) (same m)
  dsimp only at a
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    decide_eq_true (show j<152 by unfold j;omega),Bool.true_and,Bool.true_and,
    ←Triple.actual,←Triple.actual,show (140:Int)+↑j=i by unfold j;omega] at a
  exact a

def later (m : Input) : Nat → Nat
  | 0 => frame m 294
  | n+1 => Triple.push (later m n) (bit 3 (294+n))

theorem follow (m : Input) (s : Nat) : later m s=frame m (294+s) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [later,ih,←Nat.add_assoc,frame]

def blend (m : Input) (s : Nat) :=
  pack (fun i => bit (template (130+↑i)) (294+s)) 10 ||| (later m s <<< 10)

theorem location (m : Input) (s i : Nat) :
    (blend m s).testBit i=ray (field m) (294+s) (130+↑i) := by
  rw [blend,Nat.testBit_or,Nat.testBit_shiftLeft,pack_bit,follow]
  by_cases p : i<10
  · rw [decide_eq_true p,decide_eq_false (by omega),Bool.false_and,Bool.true_and,
      Bool.or_false,(Triple.given m).after _ _ (by omega),evolves]
  rw [decide_eq_false p,decide_eq_true (by omega),Bool.false_and,Bool.true_and,
    Bool.false_or,←Triple.actual,show (140:Int)+↑(i-10:Nat)=130+↑i by omega]

def slot (p : Bool × Bool) (r : Nat) :=
  (blend (representative p) ((457+r)%14) >>> r)%2^11

end Rule30.WriteChain.Switch.Arrival
