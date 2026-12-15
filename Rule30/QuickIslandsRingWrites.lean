import Rule30.QuickIslandsRingTag

/-! Locations of the true bits written by the first pass. -/
namespace Rule30.Quick.Islands.Ring.Tag

def bit (w : Tape) (i : Nat) := w[i]?.getD false
def lead (p : Nat) := if p%6=1 then 3 else 0
def span (p : Nat) := if p%6≤1 then 9 else 6
def prefixSize (w : Tape) (i : Nat) := (payload (w.take i)).length
def address (w : Tape) (i : Nat) := prefixSize w i+lead i+2

theorem bit_iff (w : Tape) (i : Nat) : bit w i=true ↔ w[i]?=some true := by
  unfold bit
  cases w[i]? with
  | none => decide
  | some b => cases b <;> decide

theorem concat (p : Nat) (x y : Tape) :
    generated p (x++y)=generated p x++generated (p+x.length) y := by
  induction x generalizing p with
  | nil => rfl
  | cons b x ih =>
    rw [List.cons_append,generated,ih,generated,List.append_assoc,List.length_cons,
      show p+1+x.length=p+(x.length+1) by omega]

theorem length_rule (p : Nat) : (rules (p%6)).length=span p := by
  have a : ∀ i : Fin 6,(rules i.val).length=(if i.val≤1 then 9 else 6) := by decide
  exact a ⟨p%6,by omega⟩

theorem rule_one (p i : Nat) : (rules (p%6))[i]?=some true ↔ i=lead p+2 := by
  by_cases l : i<9
  · have a : ∀ q : Fin 6,∀ j : Fin 9,(rules q.val)[j.val]?=some true ↔
        j.val=(if q.val=1 then 3 else 0)+2 := by decide +kernel
    exact a ⟨p%6,by omega⟩ ⟨i,l⟩
  rw [List.getElem?_eq_none (by rw [length_rule,span];split <;> omega)]
  simp [lead];split <;> omega

theorem length_mod (p : Nat) (w : Tape) : (generated p w).length%3=0 := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    have g := ih (p+1)
    rw [generated,List.length_append]
    cases b
    · simpa using g
    rw [if_pos rfl,length_rule,span]
    split <;> omega

variable {w : Tape} {i j : Nat}

theorem mod3 (w : Tape) (i : Nat) : prefixSize w i%3=0 := length_mod _ _

theorem endSize (w : Tape) : prefixSize w w.length=(payload w).length := by
  simp [prefixSize]

theorem sum (l : i<w.length) :
    prefixSize w (i+1)=prefixSize w i+(if bit w i then span i else 0) := by
  rw [prefixSize,List.take_add_one,payload,concat,List.length_append,
    List.length_take,Nat.min_eq_left (by omega),Nat.zero_add]
  rw [bit,List.getElem?_eq_getElem l]
  cases e : w[i]
  · simp [prefixSize,payload,generated]
  simp [prefixSize,payload,generated,length_rule]

theorem bound (w : Tape) (i j : Nat) (l : i≤j) (u : j≤w.length) :
    prefixSize w i≤prefixSize w j ∧ prefixSize w j≤prefixSize w i+9*(j-i) := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];omega
    have g := ih (by omega) (by omega)
    rw [sum u,span]
    repeat' split
    all_goals omega

theorem fits (l : i<w.length) (e : bit w i=true) :
    prefixSize w i≤address w i ∧ address w i<prefixSize w (i+1) := by
  rw [sum l,e,if_pos rfl,address,lead,span]
  split <;> split <;> omega

theorem inside (l : i<w.length) (e : bit w i=true) :
    address w i<(payload w).length := by
  have a := (bound w (i+1) w.length l (by omega)).1
  rw [endSize] at a
  exact Nat.lt_of_lt_of_le (fits l e).2 a

theorem positions (p : Nat) (w : Tape) (j : Nat) :
    (generated p w)[j]?=some true ↔
      ∃ i<w.length,bit w i=true ∧ j=(generated p (w.take i)).length+lead (p+i)+2 := by
  induction w generalizing p j with
  | nil => simp [generated]
  | cons b w ih =>
    let y := if b then rules (p%6) else []
    have ycell : y[j]?=some true ↔ b=true ∧ j=lead p+2 := by
      unfold y
      cases b <;> simp [rule_one]
    have d (i : Nat) : (generated p ((b::w).take (i+1))).length=
        y.length+(generated (p+1) (w.take i)).length := by
      simp [generated,y]
    have c (i : Nat) : bit (b::w) (i+1)=bit w i := by simp [bit]
    change (y++generated (p+1) w)[j]?=some true ↔ _
    constructor
    · intro h
      by_cases m : j<y.length
      · rw [List.getElem?_append_left m,ycell] at h
        exact ⟨0,by simp,h.1,by simpa [generated] using h.2⟩
      rw [List.getElem?_append_right (by omega),ih] at h
      obtain ⟨i,a,g,e⟩ := h
      exact ⟨i+1,by simpa using a,by rw [c,g],by rw [d,show p+(i+1)=p+1+i by omega];omega⟩
    rintro ⟨i,a,g,e⟩
    cases i with
    | zero =>
      have m : y[j]?=some true := ycell.mpr ⟨g,by simpa [generated] using e⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp m).choose]
      exact m
    | succ i =>
      rw [c] at g
      rw [d,show p+(i+1)=p+1+i by omega] at e
      rw [List.getElem?_append_right (by omega),ih]
      exact ⟨i,by simpa using a,g,by omega⟩

theorem located (w : Tape) (j : Nat) :
    (payload w)[j]?=some true ↔ ∃ i<w.length,bit w i=true ∧ j=address w i := by
  simp only [payload,positions,Nat.zero_add,address,prefixSize]

end Rule30.Quick.Islands.Ring.Tag
