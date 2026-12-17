import Rule30.TrackQuorumBankPatch

/-! Any receiver recovering the hidden neighboring column on arbitrary
finite western edits requires at least T+1 distinct memories at date T.
This includes time-dependent transitions and any fixed output delay. -/
namespace Rule30.TrackQuorum.Bank.Cost
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

structure Meter (α : Type) where
  initial : α
  transition : Nat → α → Bool → α
  output : Nat → α → Bool → Bool

variable {α : Type}

def memory (m : Meter α) (x : Row) : Nat → α
  | 0 => m.initial
  | t+1 => m.transition t (memory m x t) (run x t 0)

def displayed (m : Meter α) (x : Row) (t : Nat) :=
  m.output t (memory m x t) (run x t 0)

def Reads (m : Meter α) (x : Row) (lag : Nat) :=
  ∀t,displayed m x (t+lag)=run x t 1

def Exact (m : Meter α) (x : Row) (lag : Nat) := ∀y,West x y → Reads m y lag

def Capacity (m : Meter α) (x : Row) (t : Nat) (pool : List α) :=
  ∀y,West x y → memory m y t∈pool

variable {m : Meter α} {x y z : Row} {T s k d i j t lag : Nat} {pool : List α}

theorem memoryEq (a : memory m y s=memory m z s) (b : s≤t)
    (c : ∀u,s≤u → u<t → run y u 0=run z u 0) : memory m y t=memory m z t := by
  induction t with
  | zero => rw [show 0=s by omega];exact a
  | succ t ih =>
    by_cases l : s=t+1
    · rw [←l];exact a
    rw [memory,memory,ih (by omega) (fun u h g => c u h (by omega)),c t (by omega) (by omega)]

theorem Extend.memory (a : Extend x y s) (m : Meter α) (l : t≤s) :
    memory m y t=memory m x t :=
  memoryEq (s:=0) rfl (by omega) (fun _ _ h => a.before (by omega))

theorem agree (h : Reads m y lag) (g : Reads m z lag) (a : memory m y s=memory m z s)
    (b : s≤t) (c : ∀u,s≤u → u≤t+lag → run y u 0=run z u 0) :
    run y t 1=run z t 1 := by
  rw [←h,←g,displayed,displayed,
    memoryEq a (by omega : s≤t+lag) (fun u l r => c u l (by omega)),
    c (t+lag) (by omega) (by omega)]

def Delay (y : Row) (T lag d : Nat) :=
  (∀j : Nat,0<j → j≤T → run y T j=decide (j=d+1)) ∧
  (∀k,k<T+lag → run y (T+k) 0=false)

theorem programmed (x : Row) (T lag d : Nat) :
    ∃y,Edit x y 0 (T+(T+lag)) ∧ Delay y T lag d :=
  load x T (T+lag) (fun j => decide (j=d+1)) (fun _ => false)

theorem Delay.slide (a : Delay y T lag d) (b : 0<j) (c : j+k≤T) (l : j+k≤d+1) :
    run y (T+k) j=decide (j+k=d+1) := by
  induction k generalizing j with
  | zero => exact a.1 j b c
  | succ k ih =>
    have z : run y (T+k) (↑j-1)=false := by
      by_cases w : j=1
      · rw [w,Int.natCast_one,Int.sub_self]
        exact a.2 k (by omega)
      rw [show (j:Int)-1=↑(j-1:Nat) by omega,ih (by omega) (by omega) (by omega),
        decide_eq_false (by omega)]
    rw [show T+(k+1)=T+k+1 by omega,run,step,localRule,z,
      ih b (by omega) (by omega),decide_eq_false (by omega),Bool.false_or,Bool.false_xor,
      show (j:Int)+1=↑(j+1:Nat) by omega,ih (by omega) (by omega) (by omega),
      show j+1+k=j+(k+1) by omega]

theorem different (a : Delay y T lag i) (b : Delay z T lag j)
    (h : Reads m y lag) (g : Reads m z lag) (l : i<j) (k : j≤T) :
    memory m y T≠memory m z T := by
  intro e
  have c : ∀u,T≤u → u≤T+i+lag → run y u 0=run z u 0 := by
    intro u r d
    rw [←Nat.add_sub_of_le r,a.2 _ (by omega),b.2 _ (by omega)]
  have f := agree h g e (by omega : T≤T+i) c
  change run y (T+i) ↑(1:Nat)=run z (T+i) ↑(1:Nat) at f
  rw [a.slide (j:=1) (by omega) (by omega) (by omega),
    b.slide (j:=1) (by omega) (by omega) (by omega),decide_eq_true (by omega),
    decide_eq_false (by omega)] at f
  contradiction

theorem bound (a : ∀y,Edit x y 0 (T+(T+lag)) → Reads m y lag)
    (h : ∀y,Edit x y 0 (T+(T+lag)) → memory m y T∈pool) : T<pool.length := by
  classical
  by_cases l : T<pool.length
  · exact l
  let r := fun i => Classical.choose (programmed x T lag i)
  have v (i : Nat) := Classical.choose_spec (programmed x T lag i)
  obtain ⟨i,j,b,c,e⟩ := DFA.Predict.duplicate (fun i => memory m (r i) T)
    (by omega : pool.length≤T) (fun i _ => h _ (v i).1)
  exact False.elim (different (v i).2 (v j).2 (a _ (v i).1) (a _ (v j).1) b c e)

theorem growing (a : Exact m x lag) (h : Capacity m x T pool) : T<pool.length :=
  bound (T:=T) (lag:=lag) (x:=x) (m:=m)
    (fun y l => a y (l.west (unchanged x))) (fun y l => h y (l.west (unchanged x)))

theorem unbounded (a : Exact m x lag) (pool : List α) :
    ∃T y,West x y ∧ memory m y T∉pool := by
  classical
  apply Classical.byContradiction
  intro b
  exact Nat.lt_irrefl _ (growing (T:=pool.length) (pool:=pool) a
    (fun y l => Classical.byContradiction fun h => b ⟨_,y,l,h⟩))

end Rule30.TrackQuorum.Bank.Cost
