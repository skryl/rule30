import Rule30.DoubleTapeSocketTransfer

/-! The 12-tick collision reads the geometric zero and increments
the adjacent moving register exactly when the signed operand drops
from one to zero. Its two target bits are arbitrary. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
open Ruler
open Direction (Timer Loaded gateWord rawPair)
open Center (word_bit)
open Center.Reverse (short)
set_option Elab.async false

private def packet (a b h : Bool) :=
  (2*b.toNat+a.toNat) ||| (gateWord false true false h <<< 2)

set_option maxHeartbeats 2000000 in
private theorem result (a b h : Bool) (s : Fin 16) :
    let w := evolve (packet a b h ||| (s.val <<< 22)) 12
    rawPair (w.testBit 1) (w.testBit 0)=(rawPair b a+h.toNat)%4 := by
  decide +revert +kernel

variable {x : Row} {n : Nat} {h : Bool}

private theorem receive (f : Fits x 184 20 (gateWord false true false h)) :
    value (frame x 12)=(value x+h.toNat)%4 := by
  let a := x 182
  let b := x 183
  let s := Center.Reverse.word x 204 4
  have hs : s<16 := short ..
  have low : Fits x 182 2 (2*b.toNat+a.toNat) := by
    have table (a b : Bool) :
        (2*b.toNat+a.toNat).testBit 0=a ∧ (2*b.toNat+a.toNat).testBit 1=b := by
      decide +revert +kernel
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact (table a b).1.symm
    exact (table a b).2.symm
  have mid : Fits x 182 22 (packet a b h) :=
    low.join f (by cases a <;> cases b <;> decide)
  have top : Fits x 204 4 s := fun _ hi => (word_bit _ _ hi).symm
  let w := packet a b h ||| (s <<< 22)
  have all : Fits x 182 26 w :=
    mid.join top (by cases a <;> cases b <;> cases h <;> decide)
  let y : Row := fun j => w.testBit (j-182).toNat
  have p : Packed y 182 w := by
    intro i
    rw [show y (182+i)=w.testBit ((182:Int)+i-182).toNat by rfl,
      show ((182:Int)+i-182).toNat=i by omega]
  have eq (i : Nat) (hi : i<2) :
      frame x 12 (182+i)=(evolve w 12).testBit i := by
    rw [←p.after]
    apply light_cone
    intro j lo top
    have e := (all (j-182).toNat (by omega)).trans (p (j-182).toNat).symm
    rwa [show (182:Int)+↑(j-182).toNat=j by omega] at e
  change rawPair (frame x 12 (182+↑(1:Nat))) (frame x 12 (182+↑(0:Nat)))=_
  rw [eq _ (by decide),eq _ (by decide)]
  exact result a b h ⟨s,hs⟩

theorem entrance (f : Timer x n false true false) :
    Fits (frame x 5910) 184 20 (gateWord false true false (decide (n=0))) := by
  let z := Direction.fill x false true false
  have e (i : Int) (hi : 184≤i) : z i=x i := if_neg (by omega)
  have g : Loaded z n false true false := by
    refine ⟨f.1.copy (fun _ hi => e _ (by omega)),?_⟩
    intro i hi
    by_cases low : i<184
    · exact if_pos low
    exact (e _ (by omega)).trans (f.2 i (by omega) hi)
  have h := g.interface (Nat.zero_le n)
  rw [show decide (0=n)=decide (n=0) by exact decide_eq_decide.mpr (by omega)] at h
  intro i hi
  exact (Ruler.same e 5910 _ (by omega)).symm.trans (h i hi)

/-- The same raw pulse appears in the independent arithmetic of
both pairs. No restriction on the lower pair at instruction entry. -/
theorem unit (f : Timer x n false true false) :
    let hit := frame x 5911 200
    let y := frame x 5922
    Direction.second (frame x 24)=1 ∧ hit=decide (n=0) ∧ Direction.second y=1-hit.toNat ∧
      value y=(value x+hit.toNat)%4 ∧ (Cnot y 183 ↔ hit=true) := by
  obtain ⟨old,test,new⟩ := f.command
  rw [old] at new
  have write : Direction.second (frame x 5922)=1-(frame x 5911 200).toNat := by
    rw [new]
    cases frame x 5911 200 <;> decide
  have gate (w : Row) : Cnot w 183 ↔ Direction.second w=0 := by
    constructor
    · intro c
      exact (Direction.second.test w).mp c.2.2.2
    intro a
    unfold Direction.second at a
    have z : w 184=false ∧ w 185=false := by
      cases b : w 184 <;> cases d : w 185 <;> simp_all
    exact Cnot.of_clear z.1 z.2
  refine ⟨old,test,write,?_,(gate _).trans ?_⟩
  · have z := receive (entrance f)
    have eq : value (frame x 5910)=value x := by
      rw [value,(reset f).1,(reset f).2]
      rfl
    rw [←Ruler.add,eq,←test] at z
    exact z
  rw [write]
  cases frame x 5911 200 <;> decide

theorem countdown (f : Timer x n false true false) (i : Nat) (hi : i≤n) :
    value (frame x (129280*i))=(value x+3*i)%4 := by
  induction i with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin,Nat.add_zero]
    unfold value rawPair
    cases x 182 <;> cases x 183 <;> decide
  | succ i ih =>
    have live := f.remaining (m:=i) (by omega)
    rw [show n-i=n-i-1+1 by omega] at live
    rw [Nat.mul_succ,Ruler.add,next live,ih (by omega)]
    omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
