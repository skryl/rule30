import Rule30.TwoColumnTwinOrder

/-! Closed formulas for the physical signal values of every delayed trial. -/
namespace Rule30.Two.Column.Path.Twin
open Reach
open Ray (Table Label State)

private theorem checksX (p : Table 1) (q r : Label 1) (n : Nat) (d : Int) (x y : Nat) :
    let a : Paths.Place 1 := ⟨q,d,0⟩
    let w := xs q r (n+1)
    let z := Pool.tests a w
    (z.all (Pool.tableOnly p)=true ↔ p q=.decX q r) ∧
    (Pool.admit true x z=true ↔ (x:Int)+d=(n:Int)+1) ∧
    Pool.admit false y z=true ∧ Pool.last a w=r := by
  dsimp only
  induction n generalizing d with
  | zero =>
    simp only [xs,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
      Pool.tests,Pool.last,Pool.axis_cons,Paths.flag,Paths.shift,Pool.tableOnly,List.all_cons,
      List.all_nil,Pool.byAxis,Pool.project,Pool.test]
    constructor
    · cases h : p q <;> simp [Paths.lookup,h]
      exact and_congr eq_comm eq_comm
    simp [Pool.admit,Pool.limit,Pool.test]
    omega
  | succ n ih =>
    obtain ⟨e,g,v,t⟩ := ih (d-1)
    rw [show xs q r (n+1+1)=(.decX,q)::xs q r (n+1) by simp [xs,List.replicate_succ]]
    simp only [Pool.tests,Pool.last,Pool.axis_cons,Paths.flag,Paths.shift,Pool.tableOnly,
      List.all_cons,Pool.byAxis,Pool.project,Pool.test]
    constructor
    · simp only [Bool.and_eq_true,e]
      cases h : p q <;> simp [Paths.lookup,h]
      exact fun u _ => u.symm
    simp [g,v,t]
    omega

private theorem checksY (p : Table 1) (q r : Label 1) (n : Nat) (d : Int) (x y : Nat) :
    let a : Paths.Place 1 := ⟨q,0,d⟩
    let w := ys q r (n+1)
    let z := Pool.tests a w
    (z.all (Pool.tableOnly p)=true ↔ p q=.decY q r) ∧
    (Pool.admit false y z=true ↔ (y:Int)+d=(n:Int)+1) ∧
    Pool.admit true x z=true ∧ Pool.last a w=r := by
  dsimp only
  induction n generalizing d with
  | zero =>
    simp only [ys,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
      Pool.tests,Pool.last,Pool.axis_cons,Paths.flag,Paths.shift,Pool.tableOnly,List.all_cons,
      List.all_nil,Pool.byAxis,Pool.project,Pool.test]
    constructor
    · cases h : p q <;> simp [Paths.lookup,h]
      exact and_congr eq_comm eq_comm
    simp [Pool.admit,Pool.limit,Pool.test]
    omega
  | succ n ih =>
    obtain ⟨e,g,v,t⟩ := ih (d-1)
    rw [show ys q r (n+1+1)=(.decY,q)::ys q r (n+1) by simp [ys,List.replicate_succ]]
    simp only [Pool.tests,Pool.last,Pool.axis_cons,Paths.flag,Paths.shift,Pool.tableOnly,
      List.all_cons,Pool.byAxis,Pool.project,Pool.test]
    constructor
    · simp only [Bool.and_eq_true,e]
      cases h : p q <;> simp [Paths.lookup,h]
      exact fun u _ => u.symm
    simp [g,v,t]
    omega

def directX (p : Table 1) (s : State 1) (n : Nat) : Trial :=
  let r := other s.pc
  ⟨true,decide (p s.pc=.decX s.pc r),decide (s.x=n),true,decide (p r=.halt)⟩

def directY (p : Table 1) (s : State 1) (n : Nat) : Trial :=
  let r := other s.pc
  ⟨true,decide (p s.pc=.decY s.pc r),true,decide (s.y=n),decide (p r=.halt)⟩

theorem axisX (p : Table 1) (s : State 1) (n : Nat) :
    trial p s (xs s.pc (other s.pc) (n+1))=directX p s (n+1) := by
  obtain ⟨e,g,v,t⟩ := checksX p s.pc (other s.pc) n 0 s.x s.y
  simp only [trial,Paths.beginAt,directX,t,v,Trial.mk.injEq]
  simp only [true_and,and_true]
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp [e,g] <;> omega

theorem axisY (p : Table 1) (s : State 1) (n : Nat) :
    trial p s (ys s.pc (other s.pc) (n+1))=directY p s (n+1) := by
  obtain ⟨e,g,v,t⟩ := checksY p s.pc (other s.pc) n 0 s.x s.y
  simp only [trial,Paths.beginAt,directY,t,v,Trial.mk.injEq]
  simp only [true_and,and_true]
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp [e,g] <;> omega

theorem direct (p : Table 1) (s : State 1) {b h : Nat} (v : h+1<b) :
    (batch s.pc b (h+2)).map (trial p s)=[directX p s (h+1),directY p s (h+1)] := by
  rw [late s.pc v,List.map_cons,List.map_cons,List.map_nil,axisX,axisY]

end Rule30.Two.Column.Path.Twin
