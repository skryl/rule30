import Rule30.CouplerStripeSwitchArrivalProgram
import Rule30.CouplerStripeSwitchArrivalWords
import Rule30.CouplerStripeSwitchArrivalIdle

/-! The alarm uses a fixed eleven-cell station throughout the
possibly unbounded wait. Timing formulas serve only in the proof. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Triple (field code)

variable {a : Program} {n : Nat} {m : Input}

theorem Leading.early (h : Leading a n m) (t : Nat) (b : t<980*n+457) :
    ¬hit (sheet a) t := by
  have z : Agree (offset n+139) (sheet a) background := fun j l => h.vacant j (by omega)
  have w : read (sheet a) t=read background t := by
    apply encode
    intro i l
    have r := z.after t (-327+↑i+↑t) (by unfold offset;omega)
    rwa [ray,ray,Int.add_sub_cancel] at r
  unfold hit
  rw [w]
  exact absent t

theorem settle (m : Input) (n r : Nat) :
    Agree 291 (ray (field m) (980*n+457+r))
      (ray (field (representative (code m))) (294+(457+r)%14)) := by
  let s := (457+r)%14
  let t := 980*n+457+r
  let k := (t-294)/14
  have e : t=294+s+14*k := by unfold k t s;omega
  have f := ((Triple.cycle m).later (t:=294+s) (by omega)).times k
  have z := (common m).after s
  rw [←Carrier.add,←Carrier.add] at z
  intro i l
  change ray (field m) t i=_
  rw [e,f i (by omega),z i l]

theorem Leading.window (h : Leading a n m) (r : Nat) (v : r≤151) :
    read (sheet a) (980*n+457+r)=slot (code m) r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [read,Plan.Packed.pack_bit,slot,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,location]
  by_cases p : i<11
  · have b : (130:Int)+↑(r+i:Nat)≤291 := by omega
    have z := h.trace (980*n+457+r) _ (Int.le_trans b (by decide))
    rw [show offset n+(130+↑(r+i:Nat))-↑(980*n+457+r:Nat)= -327+↑i by unfold offset;omega,
      settle m n r _ b] at z
    rw [z]
  rw [decide_eq_false p]
  rfl

theorem Leading.alarm (h : Leading a n m) :
    first (sheet a) (date n) ∧ read (sheet a) (date n)=literal (code m) := by
  have f := h.window 151 (by decide)
  rw [show 980*n+457+151=date n by unfold date;omega,marker] at f
  refine ⟨⟨?_,?_⟩,f⟩
  · unfold hit
    rw [f]
    unfold literal
    cases (code m).1 <;> cases (code m).2 <;> decide
  intro t l
  by_cases v : t<980*n+457
  · exact h.early t v
  let r := t-(980*n+457)
  have b : r<151 := by unfold r;unfold date at l;omega
  unfold hit
  rw [show t=980*n+457+r by unfold r;omega,h.window r (by omega)]
  have u := recognize (code m) ⟨r,by omega⟩
  change token (slot (code m) r)=decide (r=151) at u
  rw [u,decide_eq_false (by omega)]
  decide

end Rule30.WriteChain.Switch.Arrival
