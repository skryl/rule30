import Rule30.LampStopQuintCards

/-!
The physical initializer uses the zero-state version of each action
independently. Every action consumes that same western preparation for
all incoming states. The exact canonical register is restored after
thirty ticks with its east endpoint twelve sites farther west.
-/
namespace Rule30.LampStop.Quint
open HiddenTile (Strip)
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000

def face (j : Int) (s : State) (y : Row) : Row := fun i =>
  if i<j-13 then y i else if i≤j then (initial s).bits.testBit (i-(j-13)).toNat else false

def bundle (j : Int) (a : Act) (s : State) (y : Row) :=
  plant j (initial s) (plant (j-4) (first a s) (plant (j-8) (second a s)
    (face (j-12) (a.apply s) y)))

def stock (j : Int) : List Act → Row
  | [] => fun i => decide (i%2=0)
  | a :: v => bundle j a 0 (stock (j-12) v)

def board (j : Int) (v : List Act) (s : State) := face j s (stock j v)

variable {j : Int} {x y : Row} {v w : List Act} {s : State} {a : Act}

theorem face_sites (j : Int) (s : State) (x : Row) :
    Strip (face j s x) (j-13) 14 (initial s).bits := by
  intro i l
  rw [face,if_neg (by omega),if_pos (by omega),show (j-13+↑i-(j-13)).toNat=i by omega]

theorem physical (h : Fits x j (board j v s)) : Strip x (j-13) 14 (initial s).bits := by
  intro i l
  rw [h _ (by omega)]
  exact face_sites _ _ _ i l

theorem same (j : Int) (a : Act) (s : State) (y : Row) (i : Int) (l : i<j-13) :
    bundle j a 0 y i=bundle j a s y i := by
  unfold bundle
  apply first_link a s j _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl)) _ _ l
  rw [show j-8=j-4-4 by omega]
  apply second_link a s (j-4) _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl))
  rw [show j-12=j-4-4-4 by omega]
  apply third_link a s (j-4-4) _ _ (face_sites _ _ _) (face_sites _ _ _)
  intro k r
  rw [face,face,if_pos r,if_pos r]

theorem start (h : Fits x j (board j (a::v) s)) :
    Fits x j (bundle j a s (stock (j-12) v)) := by
  intro i l
  rw [h _ l,board,face,stock]
  split
  · rename_i z
    exact same _ _ _ _ _ z
  · rename_i z
    rw [bundle,plant,if_neg z,if_pos l]

theorem one (h : Fits x j (board j (a::v) s)) :
    Fits (run x 30) (j-12) (board (j-12) v (a.apply s)) := by
  have z := start h
  rw [bundle] at z
  have u := step z (valid _)
  have f := step u (first_valid _ _)
  rw [show j-4-4=j-8 by omega] at f
  have k := step f (second_valid _ _)
  rw [←run_add,←run_add,show j-8-4=j-12 by omega] at k
  exact k

theorem run_prefix (h : Fits x j (board j (v ++ w) s)) :
    Fits (run x (30*v.length)) (j-12*↑v.length) (board (j-12*↑v.length) w (eval v s)) := by
  induction v generalizing x j s with
  | nil => simp only [List.nil_append] at h;simpa [eval,Rule30.run] using h
  | cons a v ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,eval,
      show j-12*↑(v.length+1:Nat)=j-12-12*↑v.length by omega]
    exact ih (one h)

theorem read (h : Fits x j (board j (v ++ w) s)) :
    run x (30*v.length) (j-12*↑v.length-2)=decide (eval v s=0) ∧
    run x (30*v.length) (j-12*↑v.length-3)=decide (eval v s=2) := by
  have z := physical (run_prefix h)
  have a := z 11 (by decide)
  have b := z 10 (by decide)
  rw [show j-12*↑v.length-13+↑(11:Nat)=j-12*↑v.length-2 by omega] at a
  rw [show j-12*↑v.length-13+↑(10:Nat)=j-12*↑v.length-3 by omega] at b
  have k : ∀s : State, (initial s).bits.testBit 11=decide (s=0) ∧
      (initial s).bits.testBit 10=decide (s=2) := by decide +kernel
  exact ⟨a.trans (k _).1,b.trans (k _).2⟩

theorem mark (j : Int) (v : List Act) (s : State) :
    run (board j v s) (30*v.length) (j-12*↑v.length-2)=decide (eval v s=0) := by
  have z : Fits (board j v s) j (board j (v ++ []) s) := by
    rw [List.append_nil];exact fun _ _ => rfl
  exact (read z).1

end Rule30.LampStop.Quint
