import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankLoad

/-!
East of the new gate, the entire arithmetic and the original moving reader remain unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Tape} {n N i j : Nat} {c : Bool}

theorem concat {m : Nat} (v : Tape) (n : Nat) (h : ∀r<m,x r=y r) :
    ∀r<n+m,Rec.concat v n x r=Rec.concat v n y r := by
  intro r l
  by_cases e : r<n
  · rw [Rec.concat,Rec.concat,if_pos e,if_pos e]
  rw [Rec.concat,Rec.concat,if_neg e,if_neg e,h _ (by omega)]

theorem unscan (h : ∀r<n,x r=y r) (a : Trace) :
    ∀r<n,Repeat.unscan a x r=Repeat.unscan a y r := by
  induction a generalizing x y with
  | nil => exact h
  | cons q a ih =>
    rw [Repeat.unscan,Repeat.unscan]
    apply ih
    intro r l
    rw [send,send,sameCarry (x:=x) (y:=y) (l:=r+1) (fun i z => h i (by omega))]

theorem identical (N i j : Nat) (c : Bool) :
    ∀r<depth N i j+1315+122,tape N i j c r=Recovery.data N i j c r := by
  unfold tape Recovery.data Reread.tape Double.prepare Double.wire stock Recovery.stock Reread.wire depth
  intro r l
  apply concat _ _ (concat _ _ (unscan (concat _ _ (concat _ _ digit)) Double.phase))
  omega

theorem right (N i j : Nat) (c : Bool) (t : Nat) (z : Int) (e : ↑t-1029≤z) :
    Rule30.run (initial N i j c) t z=Rule30.run (Recovery.initial N i j c) t z := by
  rw [initial,Recovery.initial,Double.translate,Double.translate,Recovery.move,Recovery.move,
    RingScan.row,RingScan.row]
  split
  · rfl
  exact through (identical N i j c) t _ (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
