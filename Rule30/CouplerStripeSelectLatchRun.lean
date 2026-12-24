import Rule30.CouplerStripeSelectLatchTape

/-! Both live bits are literal at every operation. A final read delivers an ordinary address at the nominal end of the program. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

variable {x y : Row} {i : Int} {xs : List Op} {r : Op} {s : State}

theorem step (h : Has x y i (r::xs) s) (l : 0≤i) :
    Has (right x 66) y i xs (act r s) ∧
    (r=.read → right x 66 (pos i xs+1)=true) := by
  rw [Has,tape,grow] at h
  have g := delivery h (by unfold pos;omega)
  rw [show delay 0+2=66 by decide] at g
  rw [Has,act]
  exact g

theorem raw (h : Has x y i (r::xs) s) (l : 0≤i) :
    Command (right x 56) (pos i xs+16) s.1 ∧ right x 56 (pos i xs+22)=s.2 := by
  rw [Has,tape,grow] at h
  have g := pins h (by unfold pos;omega)
  rw [show delay 0-8=56 by decide] at g
  exact g

theorem route (rs qs : List Op) (s : State) (l : 0≤i) (h : Has x y i (rs++qs) s) :
    Has (right x (66*rs.length)) y i qs (result rs s) := by
  induction rs generalizing x s with
  | nil => simpa [result] using h
  | cons a rs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,Switch.Register.add,result]
    exact ih _ (step h l).1

theorem visit (y : Row) (i : Int) (l : 0≤i) (rs : List Op)
    (a : Op) (qs : List Op) (s : State) :
    let x := seed y i (rs++a::qs) s
    let t := 66*rs.length+56
    let j := pos i qs
    Command (right x t) (j+16) (result rs s).1 ∧ right x t (j+22)=(result rs s).2 := by
  dsimp only
  rw [Switch.Register.add]
  exact raw (route rs (a::qs) s l (loaded y i (rs++a::qs) s l)) l

theorem release (rs : List Op) (s : State) (l : 0≤i)
    (h : Has x y i (rs++[.read]) s) :
    Dock (right x (66*rs.length+66)) y i ((result rs s).1 || (result rs s).2) := by
  have a := step (route rs [.read] s l h) l
  have b := a.2 rfl
  have c := a.1
  rw [Has,tape,pos,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero] at c
  rw [pos,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero] at b
  rw [Switch.Register.add]
  exact ⟨c.lower,c.carry.first,b⟩

end Rule30.WriteChain.Select.Latch
