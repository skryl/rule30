import Rule30.CouplerStripeSelectLatchRun

/-! After saving a literal address, overwrite the active address with any finite new bit stream, then recall the saved address. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def force (b : Bool) : Op := if b then .one else .zero

def overwrite (bs : List Bool) : List Op := bs.map force

def trace (bs : List Bool) : List Op := .save::(overwrite bs++[.zero])

def relay (bs : List Bool) : List Op := trace bs++[.read]

def date (bs : List Bool) := 66*(bs.length+3)

theorem append (rs qs : List Op) (s : State) :
    result (rs++qs) s=result qs (result rs s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => rw [List.cons_append,result,ih,result]

theorem pushed (b : Bool) (s : State) : act (force b) s=(b,s.2) := by
  cases b <;> rfl

theorem preserve (bs : List Bool) (s : State) :
    (result (overwrite bs) s).2=s.2 := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [overwrite,List.map_cons,result,pushed]
    exact ih _

theorem saved (bs : List Bool) (b p : Bool) :
    result (trace bs) (b,p)=(false,b) := by
  rw [trace,result,append,result,result]
  change (false,(result (overwrite bs) (false,b)).2)=(false,b)
  rw [preserve]

theorem length (bs : List Bool) : 66*(trace bs).length+66=date bs := by
  simp [trace,overwrite,date]
  omega

theorem recall (y : Row) (i : Int) (l : 0≤i) (bs : List Bool) (b p : Bool) :
    let x := seed y i (relay bs) (b,p)
    Dock (right x (date bs)) y i b := by
  have g := release (trace bs) (b,p) l (loaded y i (relay bs) _ l)
  rw [length,saved] at g
  exact g

theorem lastVisit (y : Row) (i : Int) (l : 0≤i) (bs : List Bool) (b p : Bool) :
    let x := seed y i (relay bs) (b,p)
    let t := 66*(trace bs).length+56
    Command (right x t) (i+16) false ∧ right x t (i+22)=b := by
  have a := visit y i l (trace bs) .read [] (b,p)
  rw [saved] at a
  dsimp only at a
  rw [pos,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero] at a
  exact a

end Rule30.WriteChain.Select.Latch
