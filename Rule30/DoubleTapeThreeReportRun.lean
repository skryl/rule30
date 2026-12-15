import Rule30.DoubleTapeThreeReportFinite

/-! A payload in the finite fixed-exterior construction has its exact
lower continuation. Its successor may be changed if that continuation
is restored. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
open Ruler
set_option Elab.async false

variable {m n i k : Nat} {r : Flags} {p : Cycle.Stream}

theorem boundary (s : Cycle.Stream) (q : State) (le : i≤k) :
    let y := run (mount s q k) (Cycle.time s i)
    Down y (load s i (k-i)) ∧ Mode y (Cycle.state s q i) := by
  induction i with
  | zero => exact mounted s q k
  | succ i ih =>
    obtain ⟨d,h⟩ := ih (by omega)
    rw [show k-i=(k-(i+1))+1 by omega,load] at d
    obtain ⟨_,b,c⟩ := Op.send (o:=s i) d h
    rw [Cycle.time,run_add,Cycle.state]
    exact ⟨b,c⟩

theorem payload (m : Nat) (p : Cycle.Stream) (r : Flags) (q : State) (lt : i<n) :
    let y := run (row m p r q n) (clock m p i+wait m)
    Down y ((p i).make (target m p r n (i+1))) ∧ Mode y (Cycle.state p q i) := by
  have e := Nat.mul_le_mul_left (slots m) (show i+1≤n from lt)
  have eq : slots m*i+(3*m+4)+1=slots m*(i+1) := by rw [Nat.mul_succ];unfold slots;omega
  have b : slots m*i+(3*m+4)<length m n := by unfold length;omega
  have d := (boundary (wrap m p r) q (Nat.le_of_lt b)).1
  rw [show length m n-(slots m*i+(3*m+4))=length m n-slots m*(i+1)+1 by omega,
    load,eq,Report.payload,guard_time _ _ _ _ _ (by omega),clock_time] at d
  refine ⟨d,?_⟩
  have z := ((Report.start m p r q).execute i).leave.2
  rw [←run_add] at z
  apply z.copy
  intro j lo
  have a := mono m p (Nat.le_of_lt lt)
  have c := mono m p (show i+1≤n from lt)
  rw [clock,period] at c
  have v := Ruler.same (low m p r q n) (clock m p i+wait m)
    (j-↑(clock m p i+wait m:Nat)) (by unfold date;omega)
  rwa [frame,frame,Int.sub_add_cancel] at v

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
