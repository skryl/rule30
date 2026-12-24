import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankDecode

/-!
During every pair of complete blocks the first differing ray remains fixed at all common inner phases.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Tape} {n T i j r N m : Nat} {c : Bool}

theorem start_add (r v : Nat) : start (r+v)=start r+15*v := by unfold start;omega

theorem part (u : i≤N) (v : j≤N) (c : Bool) (e : r+T≤pulses N i j) :
    trace (steps (steps (tape N i j c) (start r)) (15*T)) (depth N i j+1315) (15*T)=
      train pulse [] T := by
  obtain ⟨h,_⟩ := (ready u v c).across
  have g := shrink h.forward.train e
  rw [Nat.mul_add,steps_add,Nat.add_comm (15*r),Profile.join,reverse_cancel,
    Nat.add_comm r T,append_train] at g
  rw [start,steps_add]
  exact (List.append_inj g ((size _ _ _).trans (total T).symm)).1

theorem common (e : trace (steps x T) n T=trace (steps y T) n T) (r : Nat) (l : r≤T) :
    trace (steps x r) n r=trace (steps y r) n r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [steps_add,steps_add,Nat.add_comm r k,Profile.join,Profile.join,reverse_cancel,reverse_cancel] at e
  exact (List.append_inj e ((size _ _ _).trans (size _ _ _).symm)).2

theorem layerEq (x : Tape) (n t : Nat) :
    layer (Double.config x n) t=drop (steps x t) (n+1315) := by
  funext i
  exact east _ _ _ i

theorem together (u : i≤N) (v : j≤N) (c : Bool) (e : r+2^m+2^m≤pulses N i j)
    (w : Nat) (l : w≤15*2^m) :
    Split (layer (initial N i j c) (start (r+2^m)+w))
      (layer (initial N i j c) (start r+w)) (tap m) := by
  have d : r+2^m≤pulses N i j := Nat.le_trans (Nat.le_add_right _ _) e
  have a := written u v c d
  have s := common ((part u v c e).trans (part u v c d).symm) w l
  rw [initial,layerEq,layerEq] at a ⊢
  rw [steps_add,steps_add,Repeat.before _ _ w,Repeat.before (steps _ (start r)) _ w,s]
  exact a.walk _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
