import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRecord

/-! A forward step advances to the same entrance format with the chosen preset applied. The alignment transfers an entire prefix independently of what follows. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x y s : Tape} {n B i j d : Nat} {f : Tape → Tape}

def head (f : Tape → Tape) (B d : Nat) := steps (f (seed (d+1))) (28+15*B)
def page (f : Tape → Tape) (n B d : Nat) (data : Tape) := Rec.concat (head f B d) n data
def emit (d : Nat) (b : Bool) (s : Tape) := Rec.concat (block d b) (size d) s

theorem headAt (p : Supports f n B i j) (d : Nat) (s : Tape) :
    ∀q<n+size d, page f n B d (emit d (j != 0) s) q=head f B d q := by
  intro q h
  rw [page,Rec.concat]
  split
  · rfl
  rename_i e
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [Nat.add_sub_cancel_left,emit,Rec.concat,if_pos (by omega)]
  exact (interval (p (seed (d+1))) _ (by omega)).symm

theorem crosses (p : Supports f n B i j) (d e : Nat) (s : Tape) :
    ∀q<n+size d,steps (page f n B d (emit d (j != 0) s)) (15*rate d) q=
      head (Table.put d n f) (B+gain d) e q := by
  intro q l
  rw [through (headAt p d s) _ _ l,head,head,Table.put,←steps_add,
    show 28+15*(B+gain d)=(28+15*B+15*rate d)+lag d by rw [rate_eq];unfold lag;omega]
  exact (Divide.restored _ _ _ _ _ _ (by unfold size at l;omega)).symm

theorem reads (h : ∀q<n,x q=y q) (k : Nat) : Profile.trace x n k=Profile.trace y n k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [Profile.trace,Profile.trace,RingScan.before h,ih (same_prefix h)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
