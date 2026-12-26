import Rule30.SuccinctWestCubeCounterSelectTap

/-! A fourth independent input is placed one site west of the
35-site packet. A single fixed three-site pattern tests the three
successive results. Rejection coincides with the untouched guard. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Selector
set_option Elab.async false
set_option maxHeartbeats 5200000
attribute [local irreducible] Rule30.run

def date (k : Nat) := Triple.date (2*k)
def left (k : Nat) := Triple.left (2*k)
def board (k : Nat) (up q c r : Bool) : Row := fun i =>
  if i=left k-1 then r else Triple.board (2*k) up q c i

theorem start (k : Nat) (up q c r : Bool) :
    Ready (board k up q c r) (Triple.left (2*k)) up q c r := by
  have h := Triple.start (2*k) up q c
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i l
    rw [board,if_neg (by unfold left;omega),h.1 i l]
  · intro i
    rw [board,if_neg (by unfold left;omega),h.2 i]
  rw [board,left,if_pos rfl]

theorem unchanged (k : Nat) (up q c : Bool) :
    board k up q c true=Triple.board (2*k) up q c := by
  funext i
  rw [board]
  split
  · subst i
    exact (guard k up q c).2.symm
  rfl

theorem west (k : Nat) (up q c r : Bool) (i : Int) (l : i< -1-4*↑(date k)) :
    board k up q c r i=Dock.stripe i := by
  rw [board,if_neg (by unfold left Triple.left;unfold date at l;unfold Triple.date at *;omega)]
  exact Triple.west _ _ _ _ i l

theorem east (k : Nat) (up q c r : Bool) (i : Int) (l : left k+35≤i) :
    board k up q c r i=pattern 4 90950 i := by
  rw [board,if_neg (by omega)]
  exact Triple.east _ _ _ _ i l

theorem literals (k : Nat) (up q c r : Bool) (i : Int) :
    board k up q c r i=
      if i=left k-1 then r else if i=left k then c
      else if left k+8≤i ∧ i≤left k+10 then up
      else if i=left k+12 then !q
      else Triple.board (2*k) false false false i := by
  rw [board,Triple.literals,left]

def accept (up q c r : Bool) := !(up && q && !c && r)
def delay (up q c : Bool) := if up && q then (if c then 1 else 2) else 0

variable {x : Row} {k : Nat} {up q c r : Bool}

theorem atZero (h : Ready x (Triple.left (2*k)) up q c r) :
    run x (date k) 0=(up && q) ∧
    run x (date k+1) 0=(c ^^ (up && q)) ∧
    run x (date k+2) 0=(r ^^ (if up then !q else c)) := by
  refine ⟨?_,(Triple.report h.1).2,select h⟩
  rw [date,Triple.date,run_add]
  exact (Triple.contact (Triple.arrive h.1)).2.1

theorem first (h : Ready x (Triple.left (2*k)) up q c r) (e : accept up q c r=true) :
    firstAt x (date k+delay up q c) := by
  obtain ⟨a,b,d⟩ := atZero h
  have l : delay up q c≤2 := by unfold delay;split <;> first | decide | split <;> decide
  constructor
  · apply (gate h.1 _ l (fun v => by rw [delay,v];rfl) (fun v => by
      rw [delay,v];cases c <;> decide)).mpr
    rw [←date]
    by_cases t : (up && q)=true
    · rw [delay,t,if_pos rfl]
      cases c
      · have w : r=false := by cases r <;> simp [accept,t] at e ⊢
        have v : up=true ∧ q=true := by simpa using t
        rw [if_neg (by decide),d,w,v.1,v.2]
        rfl
      rw [if_pos rfl,b,t]
      rfl
    rw [delay,if_neg t,Nat.add_zero,a]
    exact Bool.eq_false_iff.mpr t
  intro s u
  by_cases a0 : s<date k
  · exact quiet h.1 _ a0
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a0)
  have t : (up && q)=true := by
    by_cases h0 : (up && q)=true
    · exact h0
    rw [delay,if_neg h0] at u
    omega
  rw [delay,if_pos t] at u
  rintro ⟨z,_⟩
  rcases (show j=0 ∨ j=1 by split at u <;> omega) with rfl|rfl
  · rw [Nat.add_zero,a,t] at z
    contradiction
  have g : c=false := by cases c <;> simp at u ⊢ <;> omega
  rw [b,t,g] at z
  contradiction

theorem never (k t : Nat) : ¬mark (run (board k true true false true) t) := by
  rw [unchanged]
  by_cases a : t<date k
  · exact quiet (Triple.start _ _ _ _) t a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rintro ⟨z,_⟩
  rw [date,(Triple.pinned (2*k) j).1] at z
  contradiction

theorem alarm (k : Nat) (up q c r : Bool) :
    (∃t,mark (run (board k up q c r) t)) ↔ accept up q c r=true := by
  constructor
  · rintro ⟨t,a⟩
    by_cases h : accept up q c r=true
    · exact h
    have z : up=true ∧ q=true ∧ c=false ∧ r=true := by
      cases up <;> cases q <;> cases c <;> cases r <;> first | decide | contradiction
    rw [z.1,z.2.1,z.2.2.1,z.2.2.2] at a
    exact False.elim (never k t a)
  intro e
  exact ⟨_,(first (start k up q c r) e).1⟩

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Selector
