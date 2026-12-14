import Rule30.SevenGround

/-!
Compile a list of seven-state operations into a left control tape.
It ends with an infinitely recurring clock, with period 7 on the
data. Two locality estimates, in opposite directions, make it
possible to give every independent program bit its own interval
in the initial row.
-/
namespace Rule30.Routing.Seven
open Rule30.Packet Op Sync

def tape (cs : List Bool) (x : Row) : Row := cs.foldr pull x
def result (cs : List Bool) (s : State) : State := cs.foldl (fun r b => act b r) s

theorem tape_append (cs ds : List Bool) (x : Row) :
    tape (cs++ds) x = tape cs (tape ds x) := List.foldr_append

theorem result_append (cs ds : List Bool) (s : State) :
    result (cs++ds) s = result ds (result cs s) := List.foldl_append

variable {n m : Nat} {x y : Row} {s : State} {cs ds : List Bool}

/-- The control tape left on each cut is independent of the operand. -/
theorem run_tape (e : LeftEq x (tape cs y)) :
    LeftEq (frame x cs.length) y ∧
      (Has x 0 6 (word s) → Has (frame x cs.length) 0 6 (word (result cs s))) := by
  induction cs generalizing x s with
  | nil => rw [List.length_nil,frame_zero]; exact ⟨e,id⟩
  | cons b cs ih =>
    have h := advance (s:=s) (b:=b) (y:=tape cs y) e
    have t := ih (s:=act b s) h.1
    rw [List.length_cons,Nat.add_comm,frame_add,first]
    exact ⟨t.1,fun p => t.2 (h.2 p)⟩

theorem extend (cs : List Bool) (e : Pins x n y) :
    Pins (tape cs x) (23*cs.length+n) (tape cs y) := by
  induction cs with
  | nil => simpa [tape] using e
  | cons b cs ih =>
    rw [List.length_cons,show 23*(cs.length+1)+n=23+(23*cs.length+n) by omega]
    exact pins b ih

theorem tape_eq (cs : List Bool) (e : LeftEq x y) :
    LeftEq (tape cs x) (tape cs y) := by
  intro i hi
  exact extend cs (e.pins (-i).toNat) i (by omega) hi

def clock (n : Nat) := List.replicate n false

@[simp] theorem clock_length (n : Nat) : (clock n).length = n := List.length_replicate

theorem clock_tape (n : Nat) : LeftEq ground (tape (clock n) ground) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [clock,List.replicate_succ]
    exact fixed.trans (tape_eq [false] ih)

theorem clock_run (n : Nat) (e : LeftEq x ground) :
    LeftEq (frame x n) ground ∧
      (Has x 0 6 (word s) → Has (frame x n) 0 6 (word (result (clock n) s))) := by
  simpa only [clock_length] using run_tape (s:=s) (e.trans (clock_tape n))

private theorem single {l : Int} (c : cs.length = 6) (d : ds.length = 6)
    (e : Strip ground x y l (stop n)) (lo : l-138 ≤ stop (n+1)) :
    Strip ground (tape cs x) (tape ds y) (l-138) (stop (n+1)) := by
  have shift (xs : List Bool) (a : Row) (len : xs.length = 6)
      (i : Int) (hi : i < stop n-138) : slide (tape xs a) 96 i = a (i+138) := by
    have h := (run_tape (s:=0) (cs:=xs) (x:=tape xs a) (y:=a) (fun _ _ => rfl)).1
    rw [len] at h
    rw [← h (i+138) (by unfold stop at hi; omega),frame,slide]
    congr 1
    omega
  have cycle (i : Int) (hi : i < stop n-138) : slide ground 96 i = ground (i+138) := by
    have h := (clock_run (s:=0) 6 (x:=ground) (fun _ _ => rfl)).1
    rw [← h (i+138) (by unfold stop at hi; omega),frame,slide]
    congr 1
    omega
  apply barrier lo
  constructor
  · intro i hi
    rw [shift _ _ c i hi,shift _ _ d i hi]
    exact e.same _ (by omega)
  · intro i low hi
    rw [shift _ _ c i hi,cycle i hi]
    exact e.base _ (by omega) (by omega)

theorem across {l : Int} (c : cs.length = 6*m) (d : ds.length = 6*m)
    (e : Strip ground x y l (stop n)) (lo : l-138*(m:Int) ≤ stop (n+m)) :
    Strip ground (tape cs x) (tape ds y) (l-138*(m:Int)) (stop (n+m)) := by
  induction m generalizing cs ds with
  | zero =>
    simp only [Nat.mul_zero,List.length_eq_zero_iff] at c d
    subst cs ds
    simpa [tape] using e
  | succ m ih =>
    have rest := ih (cs:=cs.drop 6) (ds:=ds.drop 6)
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      (by unfold stop at *; omega)
    have h := single (cs:=cs.take 6) (ds:=ds.take 6)
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) rest (by unfold stop at *; omega)
    rw [← tape_append,← tape_append,List.take_append_drop,List.take_append_drop,
      show l-138*(m:Int)-138=l-138*↑(m+1) by omega] at h
    exact h

/-- The more distant cells do not depend on the earlier commands,
provided a long enough common clock interval follows them. -/
theorem separate (c : cs.length = 6*m) (d : ds.length = 6*m)
    (h : Pins x (260+961*m) ground) (i : Int) (hi : i < stop m) :
    tape cs x i = tape ds x i := by
  have start : Strip ground x x (-(↑(260+961*m):Int)) (stop 0) :=
    ⟨fun _ _ => rfl, fun j hj lo => h j hj (by unfold stop at lo; omega)⟩
  have bound := across c d start (by unfold stop; omega)
  rw [Nat.zero_add] at bound
  exact bound.same i hi

theorem exterior (c : cs.length = 6*m) (i : Int) (hi : i < stop m) :
    tape cs ground i = ground i := by
  rw [separate c (ds:=clock (6*m)) (clock_length _)
    (fun _ _ _ => rfl) i hi]
  exact (clock_tape _ i (by unfold stop at hi; omega)).symm

theorem seven (s : State) : result (clock 7) s = s := by decide +revert +kernel

theorem id_clock (n : Nat) (s : State) : result (clock (7*n)) s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 7*(n+1) = 7*n+7 by omega,clock,← List.replicate_append_replicate,result_append]
    exact (seven _).trans ih

def seed (cs : List Bool) (s : State) : Row := fun i =>
  if i < 0 then tape cs ground i else if i < 6 then (word s).testBit i.toNat else false

theorem begins (cs : List Bool) (s : State) :
    LeftEq (seed cs s) (tape cs ground) ∧ Has (seed cs s) 0 6 (word s) := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega)]
  simp

/-- Every program is a finite patch on the same two periodic exteriors. -/
theorem tails (s : State) (c : cs.length = 6*m) (i : Int) :
    (i < stop m → seed cs s i = ground i) ∧ (6 ≤ i → seed cs s i = false) := by
  constructor
  · intro h
    rw [seed,if_pos (by unfold stop at h; omega)]
    exact exterior c i h
  · intro h
    simp [seed,show ¬i < 0 by omega,show ¬i < 6 by omega]

/-- One physical evolution executes the program once, then returns
the entire left background and data after every seven clock cycles. -/
theorem return_data (cs : List Bool) (s : State) (n : Nat) :
    LeftEq (frame (seed cs s) (cs.length+7*n)) ground ∧
    Has (frame (seed cs s) (cs.length+7*n)) 0 6 (word (result cs s)) := by
  have input := begins cs s
  have cut := run_tape (s:=s) input.1
  have tail := clock_run (s:=result cs s) (7*n) cut.1
  rw [frame_add]
  exact ⟨tail.1,by simpa only [id_clock] using tail.2 (cut.2 input.2)⟩

end Rule30.Routing.Seven
