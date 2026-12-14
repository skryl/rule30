import Rule30.CompassDuetDifferent

/-!
In the ternary comparison the XOR decision stops while the peer
decision promotes. The two compiled decision suffixes still differ
only at site three. Both rank and current Gray operands agree.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Packet (evolve)
open Ruler (frame)
open Radix (Program)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
theorem sample3 (b : Bool) : evolve (seed b) 6145=word b-1 := by
  cases b <;> decide +kernel

theorem suffix3 (b : Bool) (k i : Nat) :
    (device b).row (8*k+2) (-18+i)=(word b-1).testBit i := by
  have e : Chime.phase (8*k+2)=3+8*(k+4*Chime.total (8*k+2)) := by
    rw [Chime.phase];omega
  rw [Chime.Panel.row,e,period (device b) 3 _ (by rw [line];omega),
    Chime.Panel.fromSeed,spacing,←sample3]
  exact (stripe b 6145 i).symm

theorem oneBit3 (b : Bool) (k : Nat) :
    agrees (Turn.flip ((device b).row (8*k+2)) 3) (!b) (8*k+2) := by
  intro j u
  let i := (j+18).toNat
  have e : j= -18+i := by unfold i;omega
  have a : (device b).row (8*k+2) 3=(word b-1).testBit 21 := suffix3 b k 21
  rw [Turn.flip,e,a,suffix3,suffix3]
  by_cases v : i<27
  · have f : ∀ b : Bool, ∀ i : Fin 27,
        (if -18+(i.val:Int)=3 then !((word b-1).testBit 21) else (word b-1).testBit i.val)=
          (word (!b)-1).testBit i.val := by decide +kernel
    exact f b ⟨i,v⟩
  have g (t : Bool) : (word t-1).testBit i=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show word t-1<2^27 by cases t <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [if_neg (by omega),g,g]

theorem raw3 {y : Row} {b : Bool} {k : Nat} (g : agrees y b (8*k+2)) :
    Rule30.run y 14336 14318=b ∧
      ∀ t≤135168, event y t=(!b && decide (t=67584)) := by
  have e := even (n:=8*k+2) (by omega)
  have u : (Gray.gray (8*k+2)).testBit 0=true ∧ (Gray.gray (8*k+2)).testBit 1=true := by
    rw [Gray.bit,Gray.bit,second _ _ (by decide),Nat.testBit_add_one,Nat.testBit_zero,
      Nat.testBit_zero]
    simp;omega
  have z : (device b).raw y=b := by
    have a := (device b).function e
    rw [mode,u.1,u.2,Panel.raw,line] at a
    rw [Panel.raw,line,Ruler.same g _ _ (Int.le_refl _),a]
    cases b <;> rfl
  refine ⟨(raw b y).symm.trans z,?_⟩
  intro t v
  rw [event,recognized g,Panel.event,(device b).observed (stop g e),Panel.probe,
    if_pos rfl,z,(short b).1,(short b).2,if_neg (by omega : ¬2*67584<t)]
  cases b <;> by_cases r : t=67584 <;> simp [r]

theorem relay (b : Bool) (k : Nat) :
    let y := (device b).row (8*k+2)
    let z := Turn.flip y 3
    y 3=(!b) ∧ z 3=b ∧ (∀ j, j≠3 → z j=y j) ∧
    Rule30.run y 14336 14318=b ∧ Rule30.run z 14336 14318=(!b) ∧
      (∀ t≤135168, event y t=(!b && decide (t=67584))) ∧
      (∀ t≤135168, event z t=(b && decide (t=67584))) := by
  have a := raw3 (b:=b) (k:=k) (y:=(device b).row (8*k+2)) (fun _ _ => rfl)
  have v := raw3 (oneBit3 b k)
  rw [Bool.not_not] at v
  have f : (device b).row (8*k+2) 3=(!b) := (suffix3 b k 21).trans (by cases b <;> decide)
  have u := Turn.isolated ((device b).row (8*k+2)) 3
  exact ⟨f,u.1.trans (by rw [f,Bool.not_not]),u.2,a.1,v.1,a.2,v.2⟩

end Rule30.Rotor.Front.Pair.Compass.Duet
