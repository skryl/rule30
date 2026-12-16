import Rule30.ForwardLoomBobbinCompare
import Rule30.ForwardLoomSpindleCircuit

/-! Read independent Bobbin tapes in raw groups. Each ordinary
group is either a single zero or 333033. A base operand has just
one exceptional group 3333. The grouping retains every source
digit. Each raw 3 will receive the same physical advance command. -/
namespace Rule30.ForwardLoom.Plait
open Bobbin.Fifo
open Bobbin.Fifo.Depth
open HiddenTile.Ivy.Fifo (Word)

def parse : Word → List Word
  | [] => []
  | false::w => [false]::parse w
  | true::true::true::false::true::true::w => liftOne true::parse w
  | w => [w]

def raw (i k : Nat) := ((parse (tree i))[k]?).getD [false]

/-- Semantic labels used in the proof. The control reads raw groups. -/
def labels : Nat → Word
  | 0 => [false]
  | i+1 => tree i

def label (i k : Nat) := ((labels i)[k]?).getD false
def group (k : Nat) (b : Bool) := if k=0 ∧ b=false then base else liftOne b
def span (i : Nat) := (parse (tree i)).length

theorem grouped (w : Word) : parse (lift w)=w.map liftOne := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [lift,List.flatMap_cons,←lift,List.map_cons]
    cases b
    · exact congrArg (List.cons [false]) ih
    exact congrArg (List.cons (liftOne true)) ih

theorem complete (n : Nat) : (parse (tree n)).flatten=tree n := by
  cases n with
  | zero => rfl
  | succ n => rw [tree,grouped,←List.flatMap_def];rfl

theorem size (n : Nat) : span n=(labels n).length := by
  cases n with
  | zero => rfl
  | succ n => rw [span,tree,grouped,List.length_map,labels]

theorem first (n : Nat) : ∃w,tree n=true::w := by
  induction n with
  | zero => exact ⟨[true,true,true],rfl⟩
  | succ n ih =>
    obtain ⟨w,e⟩ := ih
    rw [tree,e,lift,List.flatMap_cons]
    exact ⟨[true,true,false,true,true]++lift w,rfl⟩

theorem parts (i k : Nat) : raw i k=group k (label i k) := by
  cases i with
  | zero => cases k <;> rfl
  | succ i =>
    rw [raw,tree,grouped,List.getElem?_map,label,labels,group]
    have a : ¬(k=0 ∧ (tree i)[k]?.getD false=false) := by
      rintro ⟨rfl,e⟩
      obtain ⟨w,q⟩ := first i
      rw [q] at e
      contradiction
    rw [if_neg a]
    cases (tree i)[k]? <;> rfl

theorem starts (n : Nat) : ∃w,tree (n+1)=true::true::true::false::w := by
  obtain ⟨w,h⟩ := first n
  rw [tree,h,lift,List.flatMap_cons]
  exact ⟨true::true::lift w,rfl⟩

theorem cancel {u v w : Word} (e : lift u++w=lift v) : ∃z,u++z=v := by
  induction u generalizing v with
  | nil => exact ⟨v,rfl⟩
  | cons a u ih =>
    cases v with
    | nil => cases a <;> simp [lift,liftOne] at e
    | cons b v =>
      unfold lift at e
      rw [List.flatMap_cons,List.flatMap_cons,
        List.append_assoc] at e
      have h : a=b := by
        cases a <;> cases b <;> first | rfl | simp [liftOne] at e
      subst b
      obtain ⟨z,h⟩ := ih (List.append_cancel_left e)
      exact ⟨z,by rw [List.cons_append,h]⟩

theorem unique {i j : Nat} {w : Word} (e : tree i++w=tree j) : i=j := by
  induction i generalizing j w with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨v,a⟩ := starts j
      rw [a] at e
      simp [tree,base] at e
  | succ i ih =>
    cases j with
    | zero =>
      obtain ⟨v,a⟩ := starts i
      rw [a] at e
      simp [tree,base] at e
    | succ j =>
      rw [tree,tree] at e
      obtain ⟨z,h⟩ := cancel e
      exact congrArg Nat.succ (ih h)

theorem prefixFree {i j : Nat} {w : Word} (e : labels i++w=labels j) : i=j := by
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨v,a⟩ := first j
      simp [labels,a] at e
  | succ i =>
    cases j with
    | zero =>
      obtain ⟨v,a⟩ := first i
      simp [labels,a] at e
    | succ j => exact congrArg Nat.succ (unique e)

end Rule30.ForwardLoom.Plait
