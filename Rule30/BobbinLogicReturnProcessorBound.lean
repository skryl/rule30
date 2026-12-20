import Rule30.BobbinLogicReturnProcessorCost

/-! One time for an entire circuit size, independent of the wiring,
constant inputs, answer and actual durations of the sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

theorem full (cs : List Inst) (last : Inst) {out : Bool → Tape} {n m N : Nat}
    (a : 44≤m) (f : Fits m out) (l : n+cs.length≤N) :
    (build out n last cs).length ≤ (2*cs.length+1)*pageCost N m := by
  induction cs generalizing n with
  | nil =>
    rw [build,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    exact page_cost (by omega) a f last
  | cons i cs ih =>
    have h : n≤N := by omega
    have s : Fits m store := fun b =>
      Nat.le_trans ((show ∀ b,(store b).length≤44 by decide) b) a
    have r : Fits m reset := fun b =>
      Nat.le_trans ((show ∀ b,(reset b).length≤44 by decide) b) a
    have p := page_cost h a s i
    have q := page_cost h a r i
    rw [List.length_cons] at l
    have g := ih (n:=n+1) (by omega)
    rw [build,List.length_append,List.length_append,List.length_cons,
        show 2*(cs.length+1)+1=2*cs.length+1+2 by omega,Nat.add_mul _ 2]
    omega

def width (n : Nat) := 5*((2*n+1)*pageCost n 44+1)+1
def time (n : Nat) := 5*((10*n+1)*(512*width n))+1

theorem size (last : Inst) (cs : List Inst) :
    (terminal last cs).length ≤ width cs.length := by
  have a := full cs last (n:=0) (N:=cs.length) (m:=44) (out:=stop)
    (by decide) (by unfold Fits; decide) (by omega)
  rw [terminal,program,Energy.size,width]
  change 5*_+1≤_
  omega

theorem query_size (last : Inst) (cs : List Inst) :
    (sourceWord last cs).length ≤ width cs.length := by
  have a := full cs last (n:=0) (N:=cs.length) (m:=44) (out:=resultCode)
    (by decide) (by unfold Fits; decide) (by omega)
  rw [sourceWord,Energy.size,payload,List.length_append,compile,width]
  change 5*(_+1)+1≤_
  omega

theorem timer (last : Inst) (cs : List Inst) :
    budget last cs ≤ time cs.length := by
  have p := Nat.mul_le_mul_left (10*cs.length+1) (Nat.mul_le_mul_left 512 (size last cs))
  rw [budget,time]
  omega

theorem snapshotAt (last : Inst) (cs : List Inst) :
    line source (terminal last cs) (time cs.length)=snapshot (eval [] last cs) :=
  timed last cs _ (timer last cs) (by unfold time;omega)

/-- A fixed five-rule binary queue, a polynomial explicit input and a
fixed polynomial number of ordinary commands for all circuits this size. -/
theorem reduction (last : Inst) (cs : List Inst) :
    (terminal last cs).length≤width cs.length ∧
    (line source (terminal last cs) (time cs.length)=[] ↔ eval [] last cs=true) ∧
    ((∃ t, line source (terminal last cs) t=[]) ↔ eval [] last cs=true) := by
  refine ⟨size last cs,?_,exhausts last cs⟩
  rw [snapshotAt]
  cases eval [] last cs <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
