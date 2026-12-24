import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowPrefix

/-! Each forward transition consumes exactly one record. The entire unused program survives, including infinitely many further records. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x s : Tape} {n B i j d k : Nat} {f : Tape → Tape}

def steadyTail (s : Tape) := ∀q,∃l>q, Locked l s

theorem held (a : steadyTail s) (w : drop x n=s)
    (u : At (steps x (15*k)) n (train pulse [] k)) : drop (steps x (15*k)) n=s := by
  funext q
  obtain ⟨l,h,t⟩ := a q
  have v : Window x n l s := fun z _ => congrFun w z
  exact (t v u).1 q h

theorem pulses (p : Supports f n B i j) (d : Nat) {k : Nat} (l : k≤B) :
    At (head f B d) n (train pulse [] k) := by
  have v : At (head f B d) n (train pulse [] B) := by
    rw [At,train_len,show pulse.length=15 from rfl,head,steps_add]
    exact Renew.prefixTrain (p _).ends.front (by omega)
  have t : train pulse [] B=train pulse [] k ++ train pulse [] (B-k) := by
    rw [←append_train,Nat.add_sub_of_le l]
  rw [t] at v
  exact (At.take v).1

theorem advance (p : Supports f n B i j) (d e : Nat) (a : steadyTail s) :
    steps (page f n B d (emit d (j != 0) s)) (15*rate d)=
      page (Table.put d n f) (n+size d) (B+gain d) e s := by
  let y := page f n B d (emit d (j != 0) s)
  have h := crosses p d e s
  have l : rate d≤B+gain d := by rw [rate_eq];omega
  have w : drop y (n+size d)=s := by
    funext z
    dsimp only [y,drop,page,emit]
    rw [Rec.concat,if_neg (by omega),show n+size d+z-n=size d+z by omega,
      Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
  have t : At (steps y (15*rate d)) (n+size d) (train pulse [] (rate d)) := by
    rw [At,reads h]
    exact pulses (Table.cross p d) e l
  have r := held a w t
  funext q
  conv => rhs;rw [page,Rec.concat]
  split
  · exact h q (by omega)
  rename_i v
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt v)
  rw [Nat.add_sub_cancel_left]
  exact congrFun r z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
