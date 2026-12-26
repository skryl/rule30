import Rule30.SuccinctTernaryMeterState

/-!
A fixed probe on one ray reads the exact pulse count and then the
carry marker. It need not know when the true marker is due. The first
probe to fail is indexed by the pulse count. The arithmetic output
also remains a single raw bit, with its time shifted by that count.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter

def probe (s : Stream) (j q t : Nat) :=
  let n := 10+137904*j+12*q+t
  Rule30.run (start s) n (↑n-↑(35+195134*j:Nat))

def pulse (s : Stream) (j q : Nat) :=
  !probe s j q 2 && probe s j q 3 && probe s j q 6

theorem along (s : Stream) (j q t : Nat) :
    probe s j q t=steps (steps (steps (source s) (10+137904*j)) (12*q)) t (35+195134*j) := by
  rw [←steps_add,←steps_add,←RingScan.run_eq]
  simp only [probe,start,atTime,Cascade.frame,Int.zero_add, Nat.add_assoc]

theorem before (s : Stream) (j q : Nat) (l : q<hits s j) : pulse s j q=true := by
  have h := (active s j).pulses
  rw [show hits s j=q+(1+(hits s j-q-1)) by omega,
    show 36+195134*j=35+195134*j+1 by omega] at h
  have m : Mark (steps (steps (source s) (10+137904*j)) (12*q)) (35+195134*j+1)
      (stack 1).reverse := ⟨h.split.2.split.1.future⟩
  rw [pulse,along,along,along,Field.extract m 2 (q:=.cold) (by decide +kernel),
    Field.extract m 3 (q:=.hot) (by decide +kernel),Field.extract m 6 (q:=.hot) (by decide +kernel)]
  rfl

theorem decode (s : Stream) (j : Nat) :
    let q := hits s j
    let c := incoming s j
    probe s j q 2=decide (c=0) ∧ probe s j q 3=decide (c=2) ∧
    probe s j q 4=decide (c=1) ∧ pulse s j q=false := by
  have m := (active s j).marker
  rw [show 36+195134*j=35+195134*j+1 by omega] at m
  have e : ∀c : Fin 3,c=0 ∨ c=1 ∨ c=2 := by decide
  dsimp only [pulse]
  rw [along,along,along,along]
  rcases e (incoming s j) with h|h|h <;> rw [h] at m ⊢
  · rw [Field.extract m 2 (q:=.hot) rfl,Field.extract m 3 (q:=.cold) rfl,
        Field.extract m 4 (q:=.warm) rfl]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [Field.extract m 2 (q:=.cold) rfl,Field.extract m 3 (q:=.warm) rfl,
        Field.extract m 4 (q:=.hot) rfl]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [Field.extract m 2 (q:=.cold) rfl,Field.extract m 3 (q:=.hot) rfl,
        Field.extract m 4 (q:=.warm) rfl,Field.extract m 6 (q:=.warm) rfl]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem firstFailure (s : Stream) (j : Nat) :
    (∀q<hits s j,pulse s j q=true) ∧ pulse s j (hits s j)=false :=
  ⟨before s j,(decode s j).2.2.2⟩

theorem sum (s : Stream) (j : Nat) :
    let t := 69277+137904*j+12*hits s j
    Rule30.run (start s) t (↑t-↑(98099+195134*j:Nat))=answer s j := by
  have b : ∀n : Fin 6,(pattern (residue n.val))[3]?.map Carry.bit=
      some (decide (n.val%2=1)) := by decide +kernel
  have l : total (incoming s j) (s j)<6 := by
    unfold total
    have a := Bool.toNat_le (s j 0)
    have d := Bool.toNat_le (s j 1)
    have e := Bool.toNat_le (s j 2)
    omega
  have m := installed (digit s j)
  have y : (pattern (residue (total (incoming s j) (s j))))[3]?.map Carry.bit=
      some (answer s j) := b ⟨_,l⟩
  cases h : (pattern (residue (total (incoming s j) (s j))))[3]? with
  | none => simp [h] at y
  | some r =>
    rw [h] at y
    have z := Option.some.inj (show some r.bit=some (answer s j) from y)
    have f := (Field.extract m _ h).trans z
    rw [←steps_add,show 10+12*(cost j+hits s j+5772)+3=69277+137904*j+12*hits s j by
      unfold cost;omega,show 35+(195134*j+98064)=98099+195134*j by omega] at f
    have v := (Machine.Fixed.tickSame (early s j) _ _ (by omega : 98099+195134*j<36+195134*j+98064)).trans f
    rw [←run_eq] at v
    simpa only [start,atTime,Cascade.frame,Int.zero_add] using v

end Meter
end Rule30.Succinct.Ternary
