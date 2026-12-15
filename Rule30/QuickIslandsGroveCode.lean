import Rule30.QuickIslandsGrovePack
import Rule30.QuickIslandsSimulation

/-! Each letter has a fixed location. A pair of silent toggles
at the end records the generation parameter. Padding is a function
of lengths alone. -/
namespace Rule30.Quick.Islands.Grove
abbrev Layout := Tag.Layout

def pad (d m : Nat) := ready d m/960+1

def suffix (d m : Nat) : Data :=
  [.toggle]++List.replicate d .idle++[.toggle]++List.replicate (pad d m) .idle

def record (d : Nat) (w : Data) : Data := w++suffix d w.length

def coded (d : Nat) (w : Data) := pack (record d w)

theorem preserve (d : Nat) (w : Data) (i : Nat) (l : i<w.length) :
    i<(record d w).length ∧ cell (record d w) i=cell w i ∧
      distance (record d w) i=distance w i := by
  simp only [record,List.length_append,cell,List.getElem?_append_left l,distance,
    List.take_append_of_le_length (Nat.le_of_lt l)]
  simp;omega

theorem placed (d : Nat) (w : Data) (i : Nat) :
    hit (record d w) i ↔ hit w i := by
  by_cases l : i<w.length
  · obtain ⟨a,b,c⟩ := preserve d w i l
    simp [hit,l,a,b,c]
  have neg : cell (record d w) i≠.test := by
    unfold cell record
    rw [List.getElem?_append_right (by omega)]
    cases h : (suffix d w.length)[i-w.length]? with
    | none => decide
    | some a =>
      have m := List.mem_of_getElem? h
      have n : Letter.test∉suffix d w.length := by simp [suffix,List.mem_replicate]
      intro e
      change a=.test at e
      exact n (e ▸ m)
  simp [hit,neg,l]

theorem unique_pack {w v : Data} (h : pack w=pack v) : w=v := by
  induction w generalizing v with
  | nil =>
    have e := length v
    rw [←h] at e
    change 0=4*v.length at e
    exact (List.length_eq_zero_iff.mp (by omega : v.length=0)).symm
  | cons a w ih =>
    cases v with
    | nil =>
      have e := length (a::w)
      rw [h,List.length_cons] at e
      change 0=4*(w.length+1) at e
      omega
    | cons b v =>
      have t : a=b := by
        cases a <;> cases b <;> first | rfl | simp [pack,symbol] at h
      subst b
      rw [pack,pack] at h
      rw [ih (List.append_cancel_left h)]

private theorem split_marker {m n : Nat} {w v : Data}
    (a : List.replicate m Letter.idle++(.toggle::w)=
      List.replicate n Letter.idle++(.toggle::v)) : m=n ∧ w=v := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl,(List.cons.inj a).2⟩
    | succ n => simp [List.replicate_succ] at a
  | succ m ih =>
    cases n with
    | zero => simp [List.replicate_succ] at a
    | succ n =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at a
      obtain ⟨e,q⟩ := ih (List.cons.inj a).2
      exact ⟨congrArg Nat.succ e,q⟩

theorem unique {d e : Nat} {w v : Data} (h : coded d w=coded e v) : d=e ∧ w=v := by
  have a := congrArg List.reverse (unique_pack h)
  simp only [record,suffix,List.reverse_append,List.reverse_replicate,List.append_assoc] at a
  simp only [
    List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,List.singleton_append] at a
  obtain ⟨q,t⟩ := split_marker (split_marker a).2
  exact ⟨q,List.reverse_inj.mp t⟩

theorem size (d : Nat) (w : Data) :
    (coded d w).length=4*(w.length+d+2+pad d w.length) := by
  simp [coded,length,record,suffix]
  omega

end Rule30.Quick.Islands.Grove
