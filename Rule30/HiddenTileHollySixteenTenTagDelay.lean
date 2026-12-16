import Rule30.HiddenTileHollySixteenTenTagDecision

/-! The same physical program sustains an oscillator on the low
input and breaks it on the high input. The selectable delay is
encoded in the common program, never in the detector. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream.Counter
open Count (found anchor)

def delay (n : Nat) : Program := fun k =>
  if k%(n+2)=n then 2 else if k%(n+2)=n+1 then 0 else 1
def delayPeriod (n : Nat) := period*(3*(n+2))

theorem delay.periodic (n k : Nat) : delay n (k+(n+2))=delay n k := by
  rw [delay,delay,Nat.add_mod_right]

theorem cycle (n k : Nat) : state (delay n) false k=decide (k%(n+2)=n+1) := by
  induction k with
  | zero =>
    rw [state,Nat.zero_mod,decide_eq_false (by omega)]
  | succ k ih =>
    rw [state,ih,update,delay,←Nat.mod_add_mod]
    have l := Nat.mod_lt k (show 0<n+2 by omega)
    by_cases a : k%(n+2)=n
    · rw [if_pos a,a,Nat.mod_eq_of_lt (by omega)]
      simp
    rw [if_neg a]
    by_cases b : k%(n+2)=n+1
    · rw [if_pos b,b,show n+1+1=n+2 by omega,Nat.mod_self]
      simp
    rw [if_neg b,Nat.mod_eq_of_lt (show k%(n+2)+1<n+2 by omega)]
    simp [a,b]

theorem allSafe (n k : Nat) : safe (delay n) false k := by
  intro u _
  rw [allowed,cycle,delay]
  split
  · rename_i a;simp [a]
  split
  · rename_i a;simp [a]
  simp

theorem high (n k : Nat) (l : k≤n) : state (delay n) true k=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,update,delay,Nat.mod_eq_of_lt (by omega),if_neg (show k≠n by omega),if_neg (show k≠n+1 by omega),if_pos rfl]
    exact ih (by omega)

theorem prior (n : Nat) : safe (delay n) true n := by
  intro k l
  rw [allowed,delay,Nat.mod_eq_of_lt (by omega),if_neg (by omega),if_neg (by omega)]
  simp

theorem trips (n : Nat) : ¬allowed (state (delay n) true n) (delay n n) := by
  rw [high _ _ (by omega),allowed,delay,Nat.mod_eq_of_lt (by omega),if_pos rfl]
  simp

theorem due (n : Nat) : deadline (delay n) true n=3*n+8 := by
  rw [deadline,high _ _ (by omega),if_pos rfl,atStep]
  omega

def start (e : Encoding) (b : Bool) := e.row (tape (seed b))
def paired (n : Nat) (e : Encoding) :=
  ∀b : Bool,Present (start e b) (supply (stream (delay n)) 0) (seed b)

theorem existsPair (n : Nat) : ∃e : Encoding,paired n e := by
  obtain ⟨e,h⟩ := onExteriors (delay.periodic n) (by omega)
  exact ⟨e,fun b => (h b).1⟩

variable {n : Nat} {e : Encoding}

theorem paired.running (g : paired n e) (t : Nat) :
    run (start e false) (delayPeriod n+t) sensor=run (start e false) t sensor :=
  isClock (g false) (delay.periodic n) (allSafe n) t

theorem paired.noAlarm (g : paired n e) : ¬∃t,found (start e false) t :=
  silent (g false) (allSafe n)

theorem paired.fires (g : paired n e) (t : Nat) :
    found (start e true) t ↔ ∃k,t=anchor k ∧ 3*n+8≤k := by
  rw [detector (g true) (prior n) (trips n),due]

theorem paired.difference (g : paired n e) (t : Nat) :
    run (start e true) t sensor≠run (start e false) t sensor ↔
      ∃k,t=monitor k ∧ 3*n+8≤k := by
  have a (k : Nat) : queue (stream (delay n)) (seed false) k≠[] :=
    fun h => forever (allSafe n) k ((Stream.empty _ _ _).mpr h)
  simp only [trace (g true) (g false),stopped (prior n) (trips n),due,ne_eq,a,not_false_eq_true,iff_true]

theorem paired.first (g : paired n e) :
    run (start e true) (39789*n+107447) sensor=false ∧
      run (start e false) (39789*n+107447) sensor=true ∧
      ∀t,t<39789*n+107447 → run (start e true) t sensor=run (start e false) t sensor := by
  have q := (low (g true) (prior n) (trips n) (3*n+8)).mpr (Nat.le_of_eq (due n))
  have l := (g.difference _).mpr ⟨3*n+8,rfl,Nat.le_refl _⟩
  rw [show 39789*n+107447=monitor (3*n+8) by unfold monitor;omega]
  refine ⟨q,?_,?_⟩
  · rw [q] at l
    exact (by decide : ∀w : Bool,false≠w → w=true) _ l
  intro t h
  apply Decidable.byContradiction
  intro d
  obtain ⟨k,rfl,a⟩ := (g.difference t).mp d
  unfold monitor at h
  omega

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream.Counter
