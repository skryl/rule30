import Rule30.DoubleRelayBobbinCode

/-! The finite code test preserves exhaustion in both directions.
A run of zeros on the source takes no active FIFO steps. At the
next generation boundary even a zero-only source queue is empty. -/
namespace Rule30.DoubleRelay.Bobbin.Code
open ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word)
open CTS (Program Config)
set_option Elab.async false

variable {p : Program} {key : Key p} {align : Alignment p} {c : Config p} {s : State}

def commands (key : Key p) (c : Config p) : Nat → Nat
  | 0 => 0
  | k+1 => amount key c+commands key (CTS.next c) k

def epoch (c : Config p) : Nat → Config p
  | 0 => c
  | n+1 => pass (epoch c n)

def elapsed (c : Config p) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed c n+(epoch c n).tape.length

theorem sum (s : State) (n k : Nat) :
    advance s (n+k)=advance (advance s n) k := by
  induction n generalizing s with
  | zero => simp [advance]
  | succ n ih => rw [Nat.succ_add,advance,advance,ih]

theorem run (v : Valid key align) (g : Holds key align c s) (n : Nat) :
    Holds key align (iterateSource CTS.next c n) (advance s (commands key c n)) := by
  induction n generalizing c s with
  | zero => exact g
  | succ n ih => rw [iterateSource,commands,sum];exact ih (step v g)

theorem passBy (i : Position p) (x y : Word) :
    iterateSource CTS.next (⟨i,x++y⟩ : Config p) x.length=
    ⟨shift i x.length,y++emit i x⟩ := by
  induction x generalizing i y with
  | nil => simp [iterateSource,emit,zero]
  | cons b x ih =>
    rw [List.cons_append,List.length_cons,iterateSource]
    cases b
    · rw [Nat.add_comm x.length 1,←add]
      exact ih (shift i 1) y
    change iterateSource CTS.next (⟨shift i 1,(x++y)++p.rules i⟩ : Config p) x.length=_
    rw [List.append_assoc,ih,emit,if_pos rfl,List.append_assoc,add,Nat.add_comm 1 x.length]

theorem cycle (c : Config p) : iterateSource CTS.next c c.tape.length=pass c := by
  rcases c with ⟨i,w⟩
  simpa using passBy i w []

theorem plus (c : Config p) (k n : Nat) :
    iterateSource CTS.next c (k+n)=iterateSource CTS.next (iterateSource CTS.next c k) n := by
  induction k generalizing c with
  | zero => simp [iterateSource]
  | succ k ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem source (c : Config p) (n : Nat) :
    iterateSource CTS.next c (elapsed c n)=epoch c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [elapsed,plus,ih,cycle,epoch]

theorem epochs (v : Valid key align) (g : Holds key align c s) (n : Nat) :
    Holds key align (epoch c n) (turns s n) := by
  induction n with
  | zero => exact g
  | succ n ih => rw [epoch,turns];exact generation v ih

private theorem noHigh (v : Valid key align) (i : Position p) (w : Word)
    (h : encode key i w=[]) : emit i w=[] := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact ih (shift i 1) h
    exact False.elim ((v.positive i) (List.append_eq_nil_iff.mp h).1)

private theorem emptyLater (c : Config p) (e : c.tape=[]) (n : Nat) :
    (iterateSource CTS.next c n).tape=[] := by
  induction n with
  | zero => exact e
  | succ n ih => rw [iterateSource,show CTS.next c=c by rw [CTS.next,e]];exact ih

theorem boundary (c : Config p) :
    Halts CTS.next CTS.halted c ↔ ∃n,(epoch c n).tape=[] := by
  constructor
  · rintro ⟨k,h⟩
    apply Classical.byContradiction
    intro no
    have le (m : Nat) : m≤elapsed c m := by
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have z : (epoch c m).tape≠[] := fun e => no ⟨m,e⟩
        have u := List.length_pos_iff.mpr z
        rw [elapsed]
        omega
    have d := emptyLater _ h (elapsed c k-k)
    rw [←plus,Nat.add_sub_of_le (le k),source] at d
    exact no ⟨k,d⟩
  rintro ⟨k,e⟩
  exact ⟨elapsed c k,by rw [CTS.halted,source,e]⟩

theorem drain (v : Valid key align) (g : Holds key align c s) :
    Halts CTS.next CTS.halted c ↔ drains s := by
  rw [boundary]
  constructor
  · rintro ⟨n,e⟩
    exact ⟨n,by rw [(epochs v g n).1,e,encode]⟩
  rintro ⟨n,e⟩
  refine ⟨n+1,?_⟩
  rw [epoch]
  exact noHigh v _ _ ((epochs v g n).1.symm.trans e)

end Rule30.DoubleRelay.Bobbin.Code
