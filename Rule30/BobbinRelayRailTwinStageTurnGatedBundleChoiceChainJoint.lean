import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowScreen

/-!
Two distinguishable physical outputs at the east end of the PLUS
record. One fires for front arrival and an empty rear, the other for
front arrival with a nonempty rear. Each earlier pulse resets both.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Joint

variable {x s : Tape} {n i j k t r : Nat} {a : Bool}

def word (a z : Bool) (t : Nat) := (Race.Guard.front a z).take t

theorem firstTwo (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 2 Race.plus) (u : t≤9) (l : r<2) :
    steps x t (n+r) =
      (Repeat.manyBits (word a (i==0) t).reverse Race.plusBits).testBit r := by
  let v := Race.Guard.front a (i==0)
  have q : t≤v.length := by
    have e (a z : Bool) : 9≤(Race.Guard.front a z).length := by
      cases a <;> cases z <;> decide
    exact Nat.le_trans u (e _ _)
  have f : Future x n ((v.take t).reverse.reverse ++ v.drop t) := by
    rw [List.reverse_reverse,List.take_append_drop]
    exact Race.Guard.source h
  have p := (Twin.Live.split f).1
  rw [At,List.length_reverse,List.length_take,Nat.min_eq_left q] at p
  have e : ∀k<2,drop x n k=Race.plusBits.testBit k := fun b m => w b m
  change drop (steps x t) n r=_
  rw [Repeat.before,p,fillLocalMany e _ r l,Repeat.many_ok]
  rfl

theorem bits (a z : Bool) :
    (Repeat.manyBits (word a z 8).reverse Race.plusBits).testBit 1=((!a) && z) ∧
    (Repeat.manyBits (word a z 7).reverse Race.plusBits).testBit 0=(a && z) := by
  cases a <;> cases z <;> decide +kernel

theorem gate (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 2 Race.plus) :
    steps x 8 (n+1)=((!a) && (i==0)) ∧ steps x 7 n=(a && (i==0)) := by
  have a₀ := firstTwo h w (t:=7) (r:=0) (by decide) (by decide)
  rw [Nat.add_zero] at a₀
  rw [a₀,firstTwo h w (t:=8) (by decide) (by decide)]
  exact bits ..

theorem stable (k : Nat) : ∀r<2,fillTrace (train pulse [] k) Race.plus r=Race.plus r := by
  induction k with
  | zero => intro r _;rfl
  | succ k ih =>
    intro r l
    change fillTrace pulse (fillTrace (train pulse [] k) Race.plus) r=_
    rw [fillLocalMany ih _ r l]
    change fillTrace pulse Race.plusBits.testBit r=Race.plusBits.testBit r
    rw [Repeat.many_ok]
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide +kernel

theorem preserved (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 2 Race.plus) (l : k≤i) :
    Window (steps x (15*k)) n 2 Race.plus := by
  have e := Renew.prefixTrain (r:=k) (AndWave.exactFront h) l
  have b : ∀z<2,drop x n z=Race.plus z := fun z u => w z u
  intro r hr
  change drop (steps x (15*k)) n r=_
  rw [Repeat.before,e,fillLocalMany b _ r hr]
  exact stable k r hr

theorem decoded (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 2 Race.plus) (l : k≤i) (p : 0<k) :
    steps x (15*k+8) (n+1)=((!a) && (k==i)) ∧
    steps x (15*k+7) n=(a && (k==i)) := by
  have h₁ : Primed x n pulse (15*((i-k)+k)) (Turn.lead a) :=
    by rw [Nat.sub_add_cancel l];exact h
  have t := gate (Race.consume p h₁) (preserved h w l)
  have e : (i-k==0)=(k==i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq];omega
  rw [e] at t
  rw [steps_add,steps_add]
  exact t

end Joint

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
