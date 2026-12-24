import Rule30.BobbinRelayRailTwinStageTurnGatedParityBank

/-!
Actual rows on the entire interval through the last pulse, with all unobserved cells unrestricted.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Tape} {n N i j r s : Nat} {c : Bool}

theorem shrink (h : trace (steps x (15*r)) n (15*r)=past pulse (15*r))
    (g : s≤r) : trace (steps x (15*s)) n (15*s)=train pulse [] s := by
  have e : past pulse (15*r)=train pulse [] r := by
    unfold past part
    rw [show 15*r%15=0 by omega,show 15*r/15=r by omega]
    rfl
  rw [e] at h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.mul_add,steps_add,Nat.add_comm (15*s),Profile.join,reverse_cancel,
    Nat.add_comm s k,append_train] at h
  exact (List.append_inj h ((size _ _ _).trans (total k).symm)).2

theorem entered (u : i≤N) (v : j≤N) (c : Bool) (g : r≤pulses N i j) :
    layer (initial N i j c) (start r)=cycle r := by
  obtain ⟨h,z⟩ := (ready u v c).across
  have t := shrink h.forward.train (s:=r) g
  funext q
  rw [layer,site,initial,east,start,steps_add]
  change drop (steps (steps (tape N i j c) 28) (15*r)) (depth N i j+1315) q=_
  rw [Repeat.before,t,z]
  rfl

theorem extendsTo (r : Nat) :
    ∃y,layer y (start 0)=seed ∧ layer y (start r)=cycle r := by
  refine ⟨initial r 0 0 false,entered (N:=r) (i:=0) (j:=0) (by omega) (by omega) false (r:=0) (by omega),
    entered (N:=r) (i:=0) (j:=0) (by omega) (by omega) false ?_⟩
  unfold pulses bias
  omega

theorem update (y : Row) (t q : Nat) :
    layer y (t+1) (q+2) =
      (layer y t (q+2) ^^ (layer y t (q+1) || layer y t q)) := by
  rw [layer,Rule30.run,Rule30.step,
    show site (t+1) (q+2)-1=site t (q+2) by unfold site;omega,
    show site (t+1) (q+2)+1=site t q by unfold site;omega,
    show site (t+1) (q+2)=site t (q+1) by unfold site;omega]
  rfl

theorem cone (y : Row) (t s i : Nat) (l : 2*s≤i) :
    layer y (t+s) i=steps (layer y t) s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    rw [Nat.add_comm 2 q,←Nat.add_assoc,update,steps,push,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
