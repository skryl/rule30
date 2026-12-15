import Rule30.TwoColumnPath

/-! Absolute positions of the candidate blocks. Empty stages still take 13 ticks. -/
namespace Rule30.Two.Column.Path
open Ray (Label Table State)
open Reach
variable {m : Nat} (q : Label m) (b : Nat)

def slots : Nat → List (Option (Paths.Path m))
  | 0 => []
  | h+1 => slots h++((batch q b h).map some++[none])

def count (h : Nat) := (slots q b h).length
def tick (h : Nat) := 13*count q b h
def atSlot (k : Nat) := (slots q b (k+1))[k]?.join

theorem more (h : Nat) :
    count q b (h+1)=count q b h+(batch q b h).length+1 := by
  simp [count,slots,Nat.add_assoc]

theorem grows (h : Nat) : h≤count q b h := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih => rw [more];omega

theorem later {i h : Nat} (l : i≤h) : ∃ w, slots q b h=slots q b i++w := by
  induction h with
  | zero => exact ⟨[],by rw [show i=0 by omega,List.append_nil]⟩
  | succ h ih =>
    by_cases e : i=h+1
    · exact ⟨[],by rw [e,List.append_nil]⟩
    obtain ⟨_,z⟩ := ih (by omega)
    rw [slots,z,List.append_assoc]
    exact ⟨_,rfl⟩

theorem stable {k h : Nat} (l : k<count q b h) :
    atSlot q b k=(slots q b h)[k]?.join := by
  unfold atSlot
  rcases Nat.le_total (k+1) h with g|g
  · obtain ⟨w,e⟩ := later q b g
    have u := grows q b (k+1)
    unfold count at u
    rw [e,List.getElem?_append_left (by omega)]
  obtain ⟨w,e⟩ := later q b g
  rw [e,List.getElem?_append_left l]

theorem active (h j : Nat) (l : j<(batch q b h).length) :
    atSlot q b (count q b h+j)=some (batch q b h)[j] := by
  rw [stable q b (h:=h+1) (by rw [more];omega),slots,
    List.getElem?_append_right (show (slots q b h).length≤count q b h+j by unfold count;omega),
    show count q b h+j-(slots q b h).length=j by unfold count;omega,
    List.getElem?_append_left (by rw [List.length_map];omega),
    List.getElem?_map,List.getElem?_eq_getElem l]
  rfl

theorem blank (h : Nat) :
    atSlot q b (count q b h+(batch q b h).length)=none := by
  let n := (batch q b h).length
  rw [stable q b (h:=h+1) (by rw [more];omega),slots,
    List.getElem?_append_right (show (slots q b h).length≤count q b h+n by unfold count;omega),
    show count q b h+n-(slots q b h).length=n by unfold count;omega,
    List.getElem?_append_right (by rw [List.length_map];exact Nat.le_refl _),
    List.length_map,Nat.sub_self]
  rfl

theorem locate (k : Nat) : ∃ h, count q b h≤k ∧ k<count q b (h+1) := by
  suffices ∀ h, k<count q b h → ∃ i, count q b i≤k ∧ k<count q b (i+1) from
    this (k+1) (grows q b (k+1))
  intro h
  induction h with
  | zero => intro e;exact False.elim (Nat.not_lt_zero _ e)
  | succ h ih =>
    intro e
    by_cases u : k<count q b h
    · exact ih u
    exact ⟨h,by omega,e⟩

theorem mono {i j : Nat} (l : i≤j) : count q b i≤count q b j := by
  obtain ⟨w,e⟩ := later q b l
  rw [count,count,e,List.length_append];omega

theorem duration (h : Nat) : tick q b h<tick q b (h+1) := by
  rw [tick,tick,more];omega

def idle : Trial := ⟨false,false,false,false,false⟩

def input (p : Table m) (s : State m) (b k : Nat) : Trial :=
  (atSlot s.pc b k).elim idle (trial p s)

def initial (p : Table m) (s : State m) (b : Nat) := board (input p s b)

end Rule30.Two.Column.Path
