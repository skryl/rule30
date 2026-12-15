import Rule30.TwoColumnTransferInput

/-!
A finite array of trials, one list per source step. Trailing empty
stages need no installation. Simulated time keeps advancing after
the end of the finite array.
-/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}

abbrev Deck := Nat → List Trial

def stack (u : Deck) : Nat → List Trial
  | 0 => []
  | h+1 => stack u h ++ (u h ++ [idle])

def clock (u : Deck) (h : Nat) := 13*(stack u h).length

def readout (u : Deck) (d k : Nat) : Trial := (stack u d)[k]?.getD idle

def data (u : Deck) (d : Nat) := bits (wire (readout u d)) (clock u d)
def row (u : Deck) (d : Nat) := Stream.encode.row (data u d)

variable (u : Deck)
theorem encode (d : Nat) : row u d=board (readout u d) := by
  apply implemented
  intro i l
  rw [readout,List.getElem?_eq_none l]
  rfl

theorem length (h : Nat) :
    (stack u (h+1)).length=(stack u h).length+(u h).length+1 := by
  simp [stack,Nat.add_assoc]

theorem mono (e : i≤j) : (stack u i).length≤(stack u j).length := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases t : i=j+1
    · simp [t]
    rw [length]
    have := ih (by omega)
    omega

theorem later (h : Nat) : clock u h<clock u (h+1) := by
  rw [clock,clock,length]
  omega

theorem frozen (v : i<(stack u j).length) (l : j≤d) :
    readout u d i=readout u j i := by
  induction d with
  | zero => simp [show j=0 by omega]
  | succ d ih =>
    by_cases t : j=d+1
    · rw [t]
    rw [← ih (by omega),readout,stack,List.getElem?_append_left
      (Nat.lt_of_lt_of_le v (mono _ (by omega : j≤d)))]
    rfl

theorem opening (l : h<d) (v : i≤(u h).length) :
    readout u d ((stack u h).length+i)=(u h)[i]?.getD idle := by
  rw [frozen u (j:=h+1) (by rw [length];omega) l,readout,stack,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  by_cases t : i<(u h).length
  · rw [List.getElem?_append_left t]
  rw [show i=(u h).length by omega,List.getElem?_append_right (Nat.le_refl _),
    List.getElem?_eq_none (Nat.le_refl _),Nat.sub_self]
  rfl

theorem silent (l : clock u d≤t) : ¬detector.fires (run (row u d) t) := by
  rw [encode,allTicks]
  rintro ⟨k,e,g⟩
  unfold clock at l
  rw [readout,List.getElem?_eq_none (by omega)] at g
  contradiction

theorem detect (h d : Nat) :
    (∃ t, clock u h≤t ∧ t<clock u (h+1) ∧ detector.fires (run (row u d) t)) ↔
    h<d ∧ ∃ a∈u h, a.accept=true := by
  constructor
  · rintro ⟨t,x,y,g⟩
    have z : h<d := by
      apply Nat.lt_of_not_ge
      intro v
      have := mono u v
      exact silent u (d:=d) (t:=t) (by unfold clock at *;omega) g
    rw [encode] at g
    obtain ⟨k,rfl,v⟩ := (allTicks _ _).mp g
    unfold clock at x y
    rw [length] at y
    let j := k-(stack u h).length
    have e : k=(stack u h).length+j := by unfold j;omega
    rw [e,opening _ z (by omega)] at v
    by_cases l : j<(u h).length
    · rw [List.getElem?_eq_getElem l] at v
      exact ⟨z,_,List.getElem_mem l,v⟩
    rw [List.getElem?_eq_none (by omega)] at v
    contradiction
  rintro ⟨l,a,f,g⟩
  obtain ⟨j,t,rfl⟩ := List.getElem_of_mem f
  refine ⟨13*((stack u h).length+j)+1,by unfold clock;omega,
    by rw [clock,length];omega,?_⟩
  rw [encode,testAt,opening _ l (Nat.le_of_lt t),List.getElem?_eq_getElem t]
  exact g

end Rule30.Two.Column.Path.Sheet
