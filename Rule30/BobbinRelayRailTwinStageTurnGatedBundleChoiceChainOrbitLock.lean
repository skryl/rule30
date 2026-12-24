import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitLimit

/-! A steady record is unchanged by any finite number of whole incoming pulses. The record passes the same pulse train into the next block. This property composes without an induction over the bits of the combined block. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

variable {x s u v : Tape} {n l m k w : Nat}

def Locked (l : Nat) (s : Tape) : Prop :=
  ∀⦃x : Tape⦄ ⦃n k : Nat⦄, Window x n l s →
    At (steps x (15*k)) n (train pulse [] k) →
    Window (steps x (15*k)) n l s ∧ At (steps x (15*k)) (n+l) (train pulse [] k)

theorem locked (h : Steady pulse pulse w l) : Locked l w.testBit := by
  intro x n k a b
  have q : trace (steps x (15*k)) n (15*k)=train pulse [] k := by
    rw [At,train_len,show pulse.length=15 from rfl] at b
    exact b
  have e : Window (steps x (15*k)) n l w.testBit := by
    intro j g
    change drop (steps x (15*k)) n j=_
    rw [Repeat.before,q,fillLocalMany (x:=drop x n) (y:=w.testBit) a _ _ g]
    exact h.still k j g
  exact ⟨e,h.periods e k b⟩

theorem splitWindow (e : Window x n (l+m) (Rec.concat u l v)) :
    Window x n l u ∧ Window x (n+l) m v := by
  constructor
  · intro j g;rw [e _ (by omega),Rec.concat,if_pos g]
  intro j g
  rw [Nat.add_assoc,e _ (by omega),Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]

theorem joinWindow (a : Window x n l u) (b : Window x (n+l) m v) :
    Window x n (l+m) (Rec.concat u l v) := by
  intro j g
  rw [Rec.concat]
  split
  · exact a _ (by omega)
  rw [←b _ (by omega),show n+l+(j-l)=n+j by omega]

theorem Locked.concat (h : Locked l u) (g : Locked m v) :
    Locked (l+m) (Rec.concat u l v) := by
  intro x n k p t
  obtain ⟨a,b⟩ := splitWindow p
  obtain ⟨c,d⟩ := h a t
  obtain ⟨e,f⟩ := g b d
  rw [←Nat.add_assoc]
  exact ⟨joinWindow c e,f⟩

theorem Locked.many (h : Locked l u) (z : Locked m v) (r : Nat) :
    Locked (l*r+m) (Stage.copies l u r v) := by
  induction r with
  | zero => rw [Nat.mul_zero,Nat.zero_add,Stage.copies];exact z
  | succ r ih =>
    rw [Stage.copies,show l*(r+1)+m=l+(l*r+m) by rw [Nat.mul_succ];omega]
    exact h.concat ih

theorem glue (a : Window x n l u) (b : drop x (n+l)=v) : drop x n=Rec.concat u l v := by
  funext i
  rw [drop,Rec.concat]
  split
  · exact a i (by omega)
  rw [←b,drop,show n+l+(i-l)=n+i by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
