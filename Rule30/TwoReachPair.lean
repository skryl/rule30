import Rule30.TwoReachPairLoop
import Rule30.TwoReachPairGrow

/-!
Two-step live arithmetic for arbitrary finite Minsky tables.

The two low bits are retained in a physical packet. Independent
formulas over the initial data regenerate the label and two coarse
counter comparisons at each pair boundary. Timing uses the entry
label and table size alone. These are moving samples, and the
infinite input stock need not be ultimately periodic.
-/
namespace Rule30.Two.Reach.Pair
open Ray (Table State Label)
open Register (decode)

private theorem unpack (x : Row) :
    (decode x).val.testBit 0=x 7 ∧ (decode x).val.testBit 1=x 4 := by
  simp only [decode]
  cases x 7 <;> cases x 4 <;> decide

theorem dates {m : Nat} (p : Table m) (s : State m) (i : Nat) :
    13*count s.pc (base m i)+1066≤13*count s.pc (base m (i+1)) := by
  rw [←schedule p s,←schedule p s]
  have u := Register.interval (program p s) (base m i)
  have h : base m i+1≤base m (i+1) := by rw [base_step];unfold fields;omega
  have v := Register.increasing (program p s) h
  unfold Register.tick at u
  omega

theorem all_steps {m : Nat} (p : Table m) (s : State m) (i : Nat) :
    let x := input p s
    read p s x i=source p s i ∧
    label p s.pc x i=(source p s i).pc ∧
    read p s x (i+1)=step p (read p s x i) := by
  dsimp only
  rw [full,full,control,forward];simp

namespace Grow

def raw (i : Nat) := sample start.pc (input table start) (base 5 i)

theorem raw_nonperiodic (n d : Nat) (a : 0<d) :
    ∃ i, n≤i ∧ (raw (i+d) 7≠raw i 7 ∨ raw (i+d) 4≠raw i 4) := by
  obtain ⟨i,l,u⟩ := nonperiodic n d a
  refine ⟨i,l,?_⟩
  by_cases b : raw (i+d) 7=raw i 7
  · right
    intro c
    apply u
    change decode (raw (i+d))=decode (raw i)
    apply Fin.ext
    simp only [decode,b,c]
  exact Or.inl b

theorem two_sites (k : Nat) :
    let i := junction k
    let t := after table start i (2*fields 5)
    raw i 7=false ∧ raw i 4=true ∧ raw (i+1) 7=true ∧ raw (i+1) 4=true ∧
    t 7=false ∧ t 4=false := by
  obtain ⟨a,b,c⟩ := influence k
  change decode (raw (junction k))=2 at a
  change decode (raw (junction k+1))=3 at b
  have x := unpack (raw (junction k))
  have y := unpack (raw (junction k+1))
  have z := unpack (after table start (junction k) (2*fields 5))
  rw [a] at x
  rw [b] at y
  rw [c] at z
  exact ⟨x.1.symm,x.2.symm,y.1.symm,y.2.symm,z.1.symm,z.2.symm⟩

end Grow
end Rule30.Two.Reach.Pair
