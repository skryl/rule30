import Rule30.CouplerStripeSwitchArrivalPosition
import Rule30.CouplerStripeSwitchArrivalWords
import Rule30.CouplerStripeSwitchArrivalIdle

/-! No external clock or address scan is needed. Recognize a
command and its old target at the first hit of the fixed station. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Triple (field code)

variable {a : Program} {n : Nat} {m : Input} {d : Bool}

theorem Leading.early (h : Leading a n m d) (t : Nat) (b : t<origin n d+452) :
    ¬hit (sheet a) t := by
  have z : Agree (↑(origin n d)+139) (sheet a) background := fun j l => h.vacant j (by omega)
  have w : read (sheet a) t=read background t := by
    apply encode
    intro i l
    have r := z.after t (-324+↑i+↑t) (by omega)
    rwa [ray,ray,Int.add_sub_cancel] at r
  unfold hit
  rw [w]
  exact absent t

theorem settle (m : Input) (n : Nat) (d : Bool) (r : Nat) :
    Agree 292 (ray (field m) (phase d+(origin n d+452+r)))
      (ray (field (representative (code m))) (294+(452+phase d+r)%14)) := by
  let s := (452+phase d+r)%14
  let t := phase d+(origin n d+452+r)
  let k := (t-294)/14
  have e : t=294+s+14*k := by
    have w : shift d%14=0 := by cases d <;> decide
    unfold k t s origin
    omega
  have f := ((Triple.cycle m).later (t:=294+s) (by omega)).times k
  have z := (common m).after s
  rw [←Carrier.add,←Carrier.add] at z
  intro i l
  change ray (field m) t i=_
  rw [e,f i (by omega),z i l]

theorem Leading.window (h : Leading a n m d) (r : Nat) (v : r≤152) :
    read (sheet a) (origin n d+452+r)=slot (code m) d r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [read,Plan.Packed.pack_bit,slot,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,location]
  by_cases p : i<13
  · have b : (128:Int)+↑(r+i:Nat)≤292 := by omega
    have z := h.trace (origin n d+452+r) _ (Int.le_trans b (by decide))
    rw [show ↑(origin n d)+(128+↑(r+i:Nat))-↑(origin n d+452+r:Nat)= -324+↑i by omega,
      settle m n d r _ b] at z
    rw [z]
  rw [decide_eq_false p]
  rfl

theorem Leading.alarm (h : Leading a n m d) :
    first (sheet a) (date n d) ∧ read (sheet a) (date n d)=literal (code m) d := by
  have f := h.window 152 (by decide)
  rw [show origin n d+452+152=date n d by unfold date;omega,marker] at f
  refine ⟨⟨?_,?_⟩,f⟩
  · unfold hit
    rw [f]
    unfold literal
    cases d <;> cases (code m).1 <;> cases (code m).2 <;> decide
  intro t l
  by_cases v : t<origin n d+452
  · exact h.early t v
  let r := t-(origin n d+452)
  have b : r<152 := by unfold r;unfold date at l;omega
  unfold hit
  rw [show t=origin n d+452+r by unfold r;omega,h.window r (by omega)]
  have u := recognize (code m) d ⟨r,by omega⟩
  change token (slot (code m) d r)=decide (r=152) at u
  rw [u,decide_eq_false (by omega)]
  decide

end Rule30.WriteChain.Switch.Arrival
