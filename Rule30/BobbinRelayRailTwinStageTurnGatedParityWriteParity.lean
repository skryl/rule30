import Rule30.BobbinRelayRailTwinStageTurnGatedParityWritePhysical

/-!
Opposite low bits drive the same target using two equal physical copies of each control.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def DoubleDrive (x y : Row) (a b : Nat) :=
  Diverge x y a b 122 123 ∧
  layer x a 121=layer x a 122 ∧ layer y b 121=layer y b 122

variable {x y : Row} {r s d : Nat}

theorem paritySample (h : Live x r) (u : d≤1) :
    layer x (after r+6+d) 121=(odd r ^^ odd d) ∧
    layer x (after r+6+d) 122=(odd r ^^ odd d) := by
  have v : ∀i : Fin 8,∀j : Fin 2,
      (preview i.val (16+j.val)).testBit 121=(odd i.val ^^ odd j.val) ∧
      (preview i.val (16+j.val)).testBit 122=(odd i.val ^^ odd j.val) := by decide +kernel
  have z := v ⟨r%8,by omega⟩ ⟨d,by omega⟩
  dsimp only at z
  rw [show odd (r%8)=odd r by unfold odd;apply decide_eq_decide.mpr;omega] at z
  rw [Nat.add_assoc,live h (by omega),live h (by omega),
    show 38+(6+d)=28+(16+d) by omega,
    closeup r (16+d) 121 (by decide),closeup r (16+d) 122 (by decide)]
  exact z

theorem parityWrite (h : Live x r) (k : Live y s) (g : Digit 0 r s) :
    ∃d≤1,DoubleDrive x y (after r+6+d) (after s+6+d) := by
  have p : odd r≠odd s := by
    have v : r%2≠s%2 := g.2
    unfold odd
    rcases (show r%2=0 ∧ s%2=1 ∨ r%2=1 ∧ s%2=0 by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b] <;> decide
  have step (y : Row) (s : Nat) (h : Live y s) (d : Nat) (l : d≤1) :
      layer y (after s+6+d+1) 123=
        (layer y (after s+6+d) 123 ^^ (odd s ^^ odd d)) := by
    have v := update y (after s+6+d) 121
    have z := paritySample h l
    rw [show 121+2=123 by decide,show 121+1=122 by decide,z.1,z.2,Bool.or_self] at v
    exact v
  have drive (d : Nat) (l : d≤1)
      (e : layer x (after r+6+d) 123=layer y (after s+6+d) 123) :
      DoubleDrive x y (after r+6+d) (after s+6+d) := by
    have a := paritySample h l
    have b := paritySample k l
    have v : (odd r ^^ odd d)≠(odd s ^^ odd d) := fun t => p (Bool.xor_left_inj.mp t)
    refine ⟨⟨?_,e,?_,?_,?_⟩,a.1.trans a.2.symm,b.1.trans b.2.symm⟩
    · rw [a.2,b.2];exact v
    · rw [a.2,step _ _ h d l]
    · rw [b.2,step _ _ k d l]
    rw [step _ _ h d l,step _ _ k d l,e]
    exact fun t => v (Bool.xor_right_inj.mp t)
  by_cases e : layer x (after r+6) 123=layer y (after s+6) 123
  · exact ⟨0,by decide,drive 0 (by decide) e⟩
  refine ⟨1,by decide,drive 1 (by decide) ?_⟩
  have v := step _ _ h 0 (by decide)
  have w := step _ _ k 0 (by decide)
  rw [Nat.add_zero] at v w
  rw [v,w]
  exact both (fun t => p (Bool.xor_left_inj.mp t)) (fun z => False.elim (e z))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
