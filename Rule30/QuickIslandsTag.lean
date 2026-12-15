import Rule30.Plan.Pass

/-! An ordinary four-rule cyclic tag system. Every append has even
length. Every one written by the source is at the start of its
four-bit appendant. -/
namespace Rule30.Quick.Islands.Tag
open CTS (Program Config initial)

abbrev Tape := List Bool

def rule (p : Nat) : Tape :=
  if p=0 then [false,false] else if p=1 then [true,false,false,false] else []

def machine : Program where
  size := 4
  positive := by decide
  rules i := rule i.val

def target : Rule30.Plan.Target where
  prog := machine
  mark := ⟨2,by decide⟩
  width := 4
  expands := by decide
  fits := by
    intro i
    change (rule i.val).length≤4
    unfold rule
    split
    · decide
    split <;> decide

def config (w : Tape) (j : Nat) := iterateSource CTS.next (initial machine w) j
def bit (w : Tape) (i : Nat) := w[i]?.getD false
def head (w : Tape) (j : Nat) := (config w j).tape.head?.getD false
def output (w : Tape) (j : Nat) := if head w j then rule (j%4) else []
def written (w : Tape) : Nat → Tape
  | 0 => []
  | j+1 => written w j ++ output w j

def total (w : Tape) (j : Nat) := (written w j).length

variable {w : Tape} {i j k : Nat}

theorem more (w : Tape) (j : Nat) : config w (j+1)=CTS.next (config w j) := by
  have a (c : Config machine) (k : Nat) :
      iterateSource CTS.next c (k+1)=CTS.next (iterateSource CTS.next c k) := by
    induction k generalizing c with
    | zero => rfl
    | succ k ih => exact ih (CTS.next c)
  exact a _ _

theorem phase (h : (config w j).tape≠[]) : (config w j).phase.val=j%4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [more] at h ⊢
    unfold CTS.next at h ⊢
    cases e : (config w j).tape with
    | nil => simp [e] at h
    | cons b r =>
      have m := ih (by rw [e];simp)
      change ((config w j).phase.val+1)%4=(j+1)%4
      omega

theorem tape (w : Tape) (j : Nat) :
    (config w j).tape=(w++written w j).drop j := by
  induction j with
  | zero => simp [config,written,iterateSource,initial]
  | succ j ih =>
    rw [more,written,←List.append_assoc,output,head,CTS.next]
    cases e : (config w j).tape with
    | nil =>
      have l := congrArg List.length ih
      rw [e,List.length_nil,List.length_drop] at l
      simp only [List.head?_nil,Option.getD_none,reduceCtorEq,if_false,List.append_nil]
      rw [e,List.drop_eq_nil_of_le (by omega)]
    | cons b r =>
      have m := phase (show (config w j).tape≠[] by rw [e];simp)
      have a : j<(w++written w j).length := by
        by_cases l : j<(w++written w j).length
        · exact l
        rw [e,List.drop_eq_nil_of_le (by omega)] at ih
        contradiction
      rw [List.drop_append_of_le_length (by omega),←List.drop_drop,←ih,e]
      cases b
      · simp
      change r++rule (config w j).phase.val=_
      simp [m]

theorem source (w : Tape) (j : Nat) : head w j=bit (w++written w j) j := by
  rw [head,tape,List.head?_drop,bit]

theorem original (l : j<w.length) : head w j=bit w j := by
  rw [source,bit,List.getElem?_append_left l];rfl

theorem generated (l : w.length≤j) : head w j=bit (written w j) (j-w.length) := by
  rw [source,bit,List.getElem?_append_right l];rfl

theorem mark_iff (w : Tape) (j : Nat) :
    target.marked (config w j) ↔ j%4=2 ∧ head w j=true := by
  have a : head w j=true ↔ (config w j).tape.head?=some true := by
    unfold head
    cases (config w j).tape.head? <;> simp
  rw [a,Rule30.Plan.Target.marked]
  by_cases e : (config w j).tape=[]
  · simp [e]
  rw [Fin.ext_iff]
  change (config w j).phase.val=2 ∧ _ ↔ _
  rw [phase e]

theorem count (w : Tape) (j : Nat) :
    total w (j+1)=total w j+(output w j).length := by
  rw [total,total,written,List.length_append]

theorem unit (w : Tape) (j : Nat) :
    (output w j).length%2=0 ∧ (output w j).length≤4 := by
  unfold output rule
  split
  · split
    · decide
    split <;> decide
  decide

theorem even (w : Tape) (j : Nat) : total w j%2=0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [count];have := unit w j;omega

theorem growth (w : Tape) (i j : Nat) (l : i≤j) :
    total w i≤total w j ∧ total w j≤total w i+4*(j-i) := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases a : i=j+1
    · rw [a];omega
    have := ih (by omega)
    have := unit w j
    rw [count]
    omega

theorem send (w : Tape) (i : Nat) :
    output w i=[true,false,false,false] ↔ i%4=1 ∧ head w i=true := by
  unfold output rule
  split
  · split
    · simp_all
    split <;> simp_all
  simp_all

end Rule30.Quick.Islands.Tag
