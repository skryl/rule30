import Rule30.ComplexityWindowBound
import Rule30.ComplexityHistory

/-!
A sensor only has to work on counts 0 and 1, with a *single* chosen stock.
No condition on the stock left after execution is needed. If the two
outputs preserve the counts and indicate zero, there is an upper bound on
the number of Q clock periods the sensor can transmit in preparation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def Sensor (s : Tape) (w d : Nat) : Prop :=
  ∀ {x : Tape} {n i : Nat}, 2 ≤ n → i ≤ 1 → Running x n i false → drop x n = s →
    Running (steps x d) (n+w) i (decide (i=0))

variable {s x y : Tape} {w d k m n : Nat}

theorem noFixed (g : Sensor s w d) (e : ∀i<w, reserve 1 s i=s i) : False := by
  obtain ⟨a,z⟩ := Machine.Fixed.launch 1 false s
  have u := g (by decide) (by decide) a z
  let r := steps (Machine.Fixed.load 1 false s) 12
  let j := 16+56*1
  have a' : Running r j 0 false := a.delay (i:=1) (j:=0)
  have eq : drop r j = fillTrace (stack 1) s := by
    have p := a.pulses
    dsimp only [r,j]
    rw [Repeat.before,z]
    change trace (steps (Machine.Fixed.load 1 false s) 12) (16+56*1) 12 = stack 1 at p
    rw [p]
  let v := Rec.concat r j s
  have b : ∀ i<j, r i=v i := fun _ l => (if_pos l).symm
  have c : ∀ i<j+w, r i=v i := by
    intro i l
    by_cases h : i<j
    · exact b i h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    change drop r j i=drop (Rec.concat r j s) j i
    rw [Rec.tail,eq,←fillLocalMany e (stack 1) i (by omega),reserve,Repeat.packed]
  have p := g (by decide) (by decide)
    (Machine.Fixed.localState (by decide) a' b) (show drop v j=s from Rec.tail _ _ _)
  have q := Machine.Fixed.localState (by omega) p (fun i l => (Machine.Fixed.tickSame c d i l).symm)
  have t : Running (steps r d) (j+w) 0 false := by
    dsimp only [r,j]
    rw [←steps_add,Nat.add_comm 12 d,steps_add]
    exact u.delay (i:=1) (j:=0)
  have h := (Machine.Fixed.unique (by omega) q t).2
  contradiction

theorem sameCone (e : drop x m=drop y n) (t i : Nat) (h : 2*t ≤ i) :
    steps x t (m+i)=steps y t (n+i) := by
  induction t generalizing i with
  | zero => exact congrFun e i
  | succ t ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
    rw [Nat.add_comm 2 a,←Nat.add_assoc m a 2,←Nat.add_assoc n a 2,steps,steps,push,push,
      Nat.add_assoc m a 1,Nat.add_assoc n a 1,Nat.add_assoc m a 2,Nat.add_assoc n a 2,
      ih (a+2) (by omega),ih (a+1) (by omega),ih a (by omega)]

theorem range (g : Sensor s w d) : w ≤ 2*d+18 := by
  by_cases h : w ≤ 2*d+18
  · exact h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1≤w)
  obtain ⟨a,p⟩ := Machine.Fixed.launch 0 false s
  obtain ⟨b,q⟩ := Machine.Fixed.launch 1 false s
  have A := g (by decide) (by decide) a p
  have B := g (by decide) (by decide) b q
  rw [Nat.add_comm 1 i,←Nat.add_assoc] at A B
  have u := (Machine.Finite.readPair A 0 (by decide)).1
  have v := (Machine.Finite.readPair B 0 (by decide)).1
  simp only [←steps_add,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at u v
  rw [sameCone (p.trans q.symm) (d+6) i (by omega),
      sameCone (p.trans q.symm) (d+9) i (by omega)] at u
  exact False.elim ((Nat.lt_irrefl _) (u.mp (v.mpr (by decide))))

theorem early (g : Sensor s w d) (h : walk (stack k) s w = stack k) :
    12*k < 47*w+22 := by
  apply Nat.lt_of_not_ge
  intro l
  exact noFixed g (unchanged h l 1)

theorem age (g : Sensor s w d) (h : walk (stack k) s w = stack k) :
    12*k < 94*d+868 := by
  have p := early g h
  have q := range g
  omega

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
