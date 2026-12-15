import Rule30.WatchHeadCanalLatchPort

/-! On both positives the actual later site is high, and the
west is identical through the site two places before it. Only its
immediate neighbor selects the already recorded or still pending
mark. A true late decoy on a negative is ignored. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Center (word_bit)
set_option maxRecDepth 4500

def second (n : Nat) (a b : Bool) := run (start n a b) (date n false)
def r (n : Nat) := lateSite (T n)

theorem twoSamples {y : Row} {j : Int} {a b e : Bool}
    (h : register y j=bytes a b e) : output y j=(y (j-6) && step y (j-1)) := by
  have p (k : Nat) (l : k<8) : y (j-8+↑k)=(bytes a b e).testBit k := by
    rw [←word_bit y (j-8) l,←register,h]
  have p2 := p 2 (by decide)
  have p6 := p 6 (by decide)
  have p7 := p 7 (by decide)
  rw [show j-8+↑(2:Nat)=j-6 by omega] at p2
  rw [show j-8+↑(6:Nat)=j-2 by omega] at p6
  rw [show j-8+↑(7:Nat)=j-1 by omega] at p7
  rw [output,enable,step,Int.sub_add_cancel,show j-1-1=j-2 by omega,p2,p6,p7]
  cases a <;> cases b <;> cases e <;> cases y j <;> decide +kernel

variable (n : Nat) (a b : Bool)

theorem currentRow : second n a b=stage n a b false false := by
  rw [second,late,run_add,stage,middle,edit,if_neg Bool.false_ne_true,edit,if_neg Bool.false_ne_true]

theorem occupied : second n a b (r n)=(a || b) := by
  have z := (pulses n a b).2
  rw [latePlace] at z
  exact z

theorem recorded : register (second n a b) (r n)=bytes a b false := by
  rw [currentRow]
  exact atPort ..

theorem select :
    claimed (second n a b) (r n)=(a && b) ∧
    waiting (second n a b) (r n)=(!a && b) ∧
    output (second n a b) (r n)=b := by
  have g := states (recorded n a b)
  rw [occupied] at g
  have z : (b && (a || (a || b)))=b := by cases b <;> cases a <;> decide
  simpa only [Bool.not_false,Bool.and_true,z] using g

theorem memory :
    let c := clock n a b
    let y := second n a b
    (claimed y (r n)=true ↔ c.Mark (program n).size 3 (c.row (age n true))) ∧
    (waiting y (r n)=true ↔ c.Mark (program n).size 3 (c.row (age n false))) := by
  dsimp only
  rw [(select n a b).1,(select n a b).2.1]
  exact ⟨(by rw [Bool.and_eq_true];exact (qualified n a b true).symm),
    (by rw [Bool.and_eq_true,Bool.not_eq_true'];exact (qualified n a b false).symm)⟩

theorem polarized :
    second n a true (r n-1)=a ∧ second n a true (r n)=true := by
  rw [(leads (second n a true) (r n)).2,recorded,occupied]
  cases a <;> decide +kernel

private theorem lowerSeven {i j : Int} {x y : Row} (l : i<j-1) (u : ¬i<j-8)
    (p : register x j=bytes false true false) (q : register y j=bytes true true false) :
    x i=y i := by
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=j-8+↑k := ⟨(i-(j-8)).toNat,by omega⟩
  rw [←word_bit x (j-8) (show k<8 by omega),←word_bit y (j-8) (show k<8 by omega),
    ←register,←register,p,q]
  exact (show ∀m : Fin 7,(bytes false true false).testBit m.val=
    (bytes true true false).testBit m.val by decide +kernel) ⟨k,by omega⟩

theorem indistinguishable (i : Int) (l : i<r n-1) :
    second n false true i=second n true true i := by
  by_cases u : i<r n-8
  · rw [currentRow,currentRow]
    exact (western n false true false false _ u).trans
      (western n true true false false _ u).symm
  exact lowerSeven l u (recorded n false true) (recorded n true true)

theorem replaceBit {z : Row} (h : ∀i<r n,z i=second n a b i) :
    let v := b && (a || z (r n))
    (Flare.Prefix.alarm.eventually z ↔ v=true) ∧
    ((∃t,Flare.Column.Heartbeat.lost z t) ↔ v=true) ∧
    (v=false → Dual.Guard.Silent z (date n false)) := by
  rw [currentRow] at h
  simpa only [Bool.not_false,Bool.and_true] using free n a b false h

theorem switched {z : Row} (h : ∀i<r n-1,z i=second n false true i) :
    (∃t,Flare.Column.Heartbeat.lost z t) ↔ z (r n-1)=true ∨ z (r n)=true := by
  have g : ∀i<r n,z i=second n (z (r n-1)) true i := by
    intro i l
    by_cases k : i=r n-1
    · rw [k,(polarized n _).1]
    rw [h i (by omega)]
    cases z (r n-1)
    · rfl
    exact indistinguishable n _ (by omega)
  have q := (replaceBit n (z (r n-1)) true g).2.1
  simpa only [Bool.true_and,Bool.or_eq_true] using q

end Rule30.Cable.Latch
