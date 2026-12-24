import Rule30.CouplerStripeSelectLatchSteer

/-! At each request offer a mask and read the same stored bit without consuming it. Any number of later requests can use the same record. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def asks : List Bool → List Op
  | [] => []
  | a::bs => force a:: .read::asks bs

theorem cat (bs cs : List Bool) : asks (bs++cs)=asks bs++asks cs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [asks,ih]

theorem held (bs : List Bool) (s : State) :
    (result (asks bs) s).2=s.2 := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [asks,result,result,ih]
    change (act (force b) s).2=s.2
    rw [pushed]

theorem poll (y : Row) (i : Int) (l : 0≤i) (bs cs : List Bool) (a : Bool) (s : State)
    {x : Row} (h : Has x y i (asks (bs++a::cs)) s) :
    let t := 66*(asks bs).length+66
    let j := pos i (asks cs)
    Command (right x (t+56)) (j+16) a ∧
    right x (t+56) (j+22)=s.2 ∧
    Command (right x (t+66)) j (a || s.2) ∧
    Has (right x (t+66)) y i (asks cs) (a || s.2,s.2) := by
  rw [cat,asks] at h
  have g := route (asks bs) (force a:: .read::asks cs) s l h
  have w := (step g l).1
  rw [pushed,held,←Switch.Register.add] at w
  have d := raw w l
  have e := step w l
  rw [←Switch.Register.add] at d e
  exact ⟨d.1,d.2,⟨e.1.carry.first,e.2 rfl⟩,e.1⟩

theorem releaseLast (y : Row) (i : Int) (l : 0≤i) (bs : List Bool) (s : State)
    {x : Row} (h : Has x y i (asks (bs++[false])) s) :
    Dock (right x (66*(asks bs).length+66+66)) y i s.2 := by
  obtain ⟨_,_,a,d⟩ := poll y i l bs [] false s h
  rw [Has,asks,pos,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero,tape] at d
  rw [asks,pos,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero] at a
  exact ⟨d.lower,a⟩

end Rule30.WriteChain.Select.Latch
