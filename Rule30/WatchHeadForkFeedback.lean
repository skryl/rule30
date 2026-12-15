import Rule30.WatchHeadForkInstall

/-! At fixed length the same XOR operation encodes every count up
to a chosen bound by moving just one true operand. A fresh second
stage uses the resulting zero flag to choose between zero and an
arbitrarily large new count. Its last Boolean output is forced low
in both cases. The timing alone controls its own outgoing flag. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

open HeadGauge (train serial toggle hold park serial_result trained balance
  balance_cons balance_append balance_nil parked)

def compareAt (n k : Nat) (l : k≤n) : Stage where
  radius := n
  jobs := serial (n+k) (n-k)
  size := by simp [serial,train];omega

theorem comparison (n k : Nat) (l : k≤n) :
    let a := compareAt n k l
    a.valid false ∧ a.due false=k ∧ a.result false=decide (k=0) ∧
    answer false a.jobs=true := by
  dsimp only [Stage.valid,Stage.due,Stage.value,Stage.result,compareAt]
  rw [(serial_result _ _).2.2]
  exact ⟨by omega,by omega,decide_eq_decide.mpr (by omega),(serial_result _ _).1⟩

def reset (n : Nat) := List.replicate n park

def amplify (n : Nat) (u : Job) : Stage where
  radius := n
  jobs := u::(train n++reset n)
  size := by simp [train,reset];omega

theorem cleared (n : Nat) (q : Bool) (z : Int) :
    balance z q (reset n)=z+↑n ∧ answer q (reset (n+1))=false := by
  induction n generalizing q z with
  | zero =>
    simp [reset,balance_nil,answer,parked]
  | succ n ih =>
    have s (m : Nat) : reset (m+1)=park::reset m := List.replicate_succ
    rw [s n,s (n+1),answer,parked,balance_cons,parked,
      (ih false (HeadGauge.update z false)).1,(ih false z).2]
    simp [HeadGauge.update]
    omega

theorem amplifier (n : Nat) (u : Job) (q : Bool) :
    let a := amplify n u
    a.valid q ∧ a.due q=(if u.act q then 0 else n+1) ∧ a.result q=u.act q := by
  dsimp only [Stage.valid,Stage.due,Stage.value,Stage.result,amplify]
  rw [balance_cons,balance_append,(cleared n _ _).1,(trained n _ _).2.2]
  cases u.act q <;> simp [HeadGauge.update] <;> omega

theorem clearedOutput (n : Nat) (u : Job) (q : Bool) :
    answer q (amplify (n+1) u).jobs=false := by
  have app (a b : Program) (v : Bool) : answer v (a++b)=answer (answer v a) b := by
    induction a generalizing v with
    | nil => rfl
    | cons w a ih => rw [List.cons_append,answer,answer,ih]
  rw [amplify,answer,app,(cleared n _ 0).2]

theorem lowerIndependent (a b : Stage) (q u : Bool) (as : Script) (us : Program)
    (e : a.radius=b.radius) (i : Int) (l : i<a.start 0) :
    (Code.mk q (a::as) us).seed i=(Code.mk u (b::as) us).seed i := by
  have m : a.start 0=b.start 0 := by rw [Stage.start,Stage.start,a.size,b.size,e]
  have p := a.proper 0
  rw [Code.seed,Code.seed,if_pos (by omega),if_pos (by omega)]
  dsimp only
  rw [layout_step,layout_step,Stage.place,Stage.place,paste,paste,if_pos l,
    if_pos (by omega),Stage.exit,Stage.exit,m,Stage.phase,Stage.phase,Stage.time,Stage.time,e]

end Rule30.HeadFork
