import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWritePairs

/-!
The target flips over half its cycle. Therefore at least one of four raw control phases has an odd number of highs on the lower register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def control (x : Row) (o d : Int) (t : Nat) := rail x o t (d-2)

def samples (x : Row) (o d : Int) (t : Nat) (k : Nat) := control x o d (t+4*k)

variable {x : Row} {o d : Int} {t T p : Nat}

theorem fold (a : Toggle x o d T p) (u : T≤t) (n : Nat) :
    rail x o (t+n) d=(parity (fun s => control x o d (t+s)) n ^^ rail x o t d) := by
  induction n with
  | zero => rw [parity,Bool.false_xor];rfl
  | succ n ih =>
    rw [←Nat.add_assoc,(actual (a (t+n) (by omega)).2).2.2.2,ih,parity]
    rw [←Bool.xor_assoc, Bool.xor_comm (rail x o (t+n) (d-2))]
    rfl

theorem quarter (a : Toggle x o d T p) (u : T≤t) (n : Nat) :
    rail x o (t+4*n) d=
      (parity (fun j => parity (fun s => samples x o d (t+s) j) 4) n ^^ rail x o t d) := by
  induction n with
  | zero => rw [parity,Bool.false_xor];rfl
  | succ n ih =>
    have z := fold a (t:=t+4*n) (by omega) 4
    have e : (fun s => control x o d (t+4*n+s))=(fun s => samples x o d (t+s) n) := by
      funext s
      rw [samples,show t+4*n+s=t+s+4*n by omega]
    rw [e,ih] at z
    rw [Nat.mul_succ,←Nat.add_assoc,z,←Bool.xor_assoc]
    rw [Bool.xor_comm (parity _ 4)]
    rfl

theorem nonempty {f : Nat → Bool} {n : Nat} (a : parity f n=true) :
    ∃i<n,f i=true := by
  apply Classical.byContradiction
  intro g
  have b : parity f n=parity (fun _ => false) n := by
    apply agrees
    intro i l
    cases z : f i with
    | false => rfl
    | true => exact False.elim (g ⟨i,l,z⟩)
  rw [b,nil] at a
  contradiction

theorem phase {n : Nat} (a : Toggle x o d T (4*n)) (u : T≤t) :
    ∃s<4,parity (samples x o d (t+s)) n=true := by
  have q := (a t u).1
  rw [quarter a u,←swap (fun s j => samples x o d (t+s) j)] at q
  apply nonempty (f:=fun s => parity (samples x o d (t+s)) n)
  cases e : parity (fun s => parity (samples x o d (t+s)) n) 4 with
  | true => rfl
  | false =>
    rw [e,Bool.false_xor] at q
    cases y : rail x o t d <;> simp [y] at q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
