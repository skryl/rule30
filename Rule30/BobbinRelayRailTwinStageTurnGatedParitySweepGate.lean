import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoinMachine

/-!
A programmable western continuation driven by exactly the original arithmetic pulses.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Keep the complete arithmetic prefix, replacing just the western
receiver by a new finite patch with the same checkerboard beyond it. -/
def fit (N i j : Nat) (c : Bool) (x : Tape) : Row :=
  Double.config (Rec.concat (tape N i j c) (depth N i j+1315) x) (depth N i j)

def script (r : Nat) := train pulse [] r ++ Double.phase

theorem prefix (x y : Tape) (n t : Nat) :
    ∀i<n,steps (Rec.concat x n y) t i=steps x t i := by
  induction t with
  | zero => exact fun i l => if_pos l
  | succ t ih =>
    rw [steps,steps]
    exact Rec.pushSame ih

theorem reload (x y : Tape) (n t : Nat) :
    drop (steps (Rec.concat x n y) t) n=fillTrace (trace (steps x t) n t) y := by
  have a : trace (steps (Rec.concat x n y) t) n t=trace (steps x t) n t :=
    (Profile.launch (prefix x y n t) t).trans
      (Profile.launch (x:=steps x t) (y:=steps x t) (n:=n) (fun _ _ => rfl) t).symm
  rw [Repeat.before,a,Rec.tail]

variable {N i j r : Nat}

theorem feed (u : i≤N) (v : j≤N) (c : Bool) (e : r≤pulses N i j) :
    trace (steps (tape N i j c) (start r)) (depth N i j+1315) (start r)=script r := by
  obtain ⟨h,_⟩ := (Bank.ready u v c).across
  obtain ⟨m,d⟩ := Nat.exists_eq_add_of_le (charged j)
  have b : At (steps (tape N i j c) 28) (depth N i j+1315)
      (train pulse (residual (j != 0) c) (rearCount j)) := h.backward
  rw [d,Nat.add_comm 2 m] at b
  have a : trace (steps (tape N i j c) 28) (depth N i j+1315) 28=Double.phase :=
    (At.take (a:=Double.phase) (b:=pulse.drop 13++train pulse (residual (j != 0) c) m) b).1
  have k := shrink h.forward.train e
  rw [start,steps_add,Nat.add_comm 28 (15*r),Profile.join,reverse_cancel,a,k,script]

theorem loaded (u : i≤N) (v : j≤N) (c : Bool) (x : Tape) (e : r≤pulses N i j) :
    layer (fit N i j c x) (start r)=fillTrace (script r) x := by
  rw [fit,layerEq,reload,feed u v c e]

theorem observed (u : i≤N) (v : j≤N) (c : Bool) (x : Tape) (e : r≤pulses N i j)
    (w q : Nat) (k : ray w≤q) :
    layer (fit N i j c x) (date (endAt r) w+1) q=
      fillTrace (List.replicate (50+w) cold ++ script r) x q := by
  rw [show date (endAt r) w+1=start r+(50+w) by unfold date endAt;omega,
    cone _ _ _ _ (by unfold ray at k;omega),loaded u v c x e,coldTrace,fill_append]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
