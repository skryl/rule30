import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualRead

/-!
A common 195-ray guard physically combines the unary end with the signed
marker. After fifteen ticks its neighboring sites 13 and 14 form two
active-low outputs. They distinguish waiting, zero payment and positive
payment without sampling the carrier or its sign.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

variable {x y : Tape} {n i j k t : Nat} {a : Bool}

/-- The first nine guard updates are fixed by the entering pulse or
marker. The subwindow at locations 13 and 14 six ticks later depends
only on this word. -/
def word (a z : Bool) :=
  Repeat.manyBits ((Race.Guard.front a z).take 9).reverse (Race.Guard.bits false)

theorem image (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 195 (Race.Guard.bits false).testBit) :
    Window (steps x 9) n 195 (word a (i==0)).testBit := by
  let v := Race.Guard.front a (i==0)
  have q : 9≤v.length := by
    have e (a z : Bool) : 9≤(Race.Guard.front a z).length := by
      cases a <;> cases z <;> decide
    exact e _ _
  have f : Future x n ((v.take 9).reverse.reverse ++ v.drop 9) := by
    rw [List.reverse_reverse,List.take_append_drop]
    exact Race.Guard.source h
  have p := (Twin.Live.split f).1
  rw [At,List.length_reverse,List.length_take,Nat.min_eq_left q] at p
  have a₁ : ∀j<195,drop x n j=(Race.Guard.bits false).testBit j := fun j l => w j l
  intro j l
  change drop (steps x 9) n j=_
  rw [Repeat.before,p,fillLocalMany a₁ _ j l,Repeat.many_ok];rfl

theorem cone (w : Window x n 195 y) (u : 2*t≤k) (l : k<195) :
    steps x t (n+k)=steps y t k := by
  induction t generalizing k with
  | zero => exact w k l
  | succ t ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
    rw [Nat.add_comm 2 b,←Nat.add_assoc,steps,steps,push,push,Nat.add_assoc n b 1,Nat.add_assoc n b 2]
    rw [ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]

theorem codes (a z : Bool) :
    let x := steps (word a z).testBit 6
    x 12=false ∧ x 13=(!(a && z)) ∧ x 14=(!(!a && z)) := by
  cases a <;> cases z <;> decide +kernel

theorem pair (h : Primed x n pulse (15*i) (Turn.lead a))
    (w : Window x n 195 (Race.Guard.bits false).testBit) :
    steps x 15 (n+12)=false ∧ steps x 15 (n+13)=(!(a && (i==0))) ∧ steps x 15 (n+14)=(!(!a && (i==0))) := by
  have r := image h w
  rw [show 15=9+6 by rfl,steps_add,cone (t:=6) (k:=12) r (by decide) (by decide),
    cone (t:=6) (k:=13) r (by decide) (by decide),
    cone (t:=6) (k:=14) r (by decide) (by decide)]
  exact codes ..

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
