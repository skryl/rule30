import Rule30.LampStopQuintTwinGate

/-!
Each stage has two independent input sites and an intermediate
editable instruction. The following statements apply at every
stage of the same ordinary run. Replacing one operand leaves the
rest of the program intact.
-/
namespace Rule30.LampStop.Quint.Twin
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Job := Table × Bool
def eval : List Job → Bool → Bool
  | [], b => b
  | (t,o) :: v, b => eval v (output t b o)

def deck (z : Row) (j : Int) : List Job → Row
  | [] => z
  | (t,o) :: v => install j t o (deck z (j-28) v)

def field (z : Row) (j : Int) (v : List Job) (b : Bool) :=
  face j (branch b) (deck z j v)

def start := field (fun i => decide (i%2=0))

variable {x z : Row} {j : Int} {b o : Bool} {t : Table} {u v : List Job}

theorem append (u v : List Job) (b : Bool) : eval (u ++ v) b=eval v (eval u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons a u ih =>
    cases a
    rw [List.cons_append,eval,eval,ih]

theorem one (h : Fits x j (field z j ((t,o) :: v) b)) :
    run x 20 (j-13)=(b ^^ o) ∧
    Fits (run x 70) (j-28) (field z (j-28) v (output t b o)) ∧
    ∀e,Fits (run (edited x j e) 50) (j-28)
      (field z (j-28) v (output t b (b ^^ e))) := by
  rw [field,deck] at h
  exact gate h

theorem pins (h : Fits x j (field z j ((t,o) :: v) b)) (r e : Bool) :
    x (j-4)=b ∧ x (j-14)=o ∧
    Fits (put (put x (j-14) e) (j-4) r) j (field z j ((t,e) :: v) r) := by
  change Fits x j (board j t b o (deck z (j-28) v)) at h
  exact independent h r e

theorem operand (h : Fits x j (field z j ((t,o) :: v) b)) (e : Bool) :
    Fits (put x (j-14) e) j (field z j ((t,e) :: v) b) := by
  have h' := pins h b e
  intro i l
  by_cases a : i=j-4
  · rw [a,put,if_neg (by omega),h'.1]
    exact ((pins h'.2.2 b e).1).symm.trans (h'.2.2 _ (by omega))
  have z := h'.2.2 i l
  rwa [put,if_neg a] at z

theorem travel (h : Fits x j (field z j (u ++ v) b)) :
    Fits (run x (70*u.length)) (j-28*↑u.length)
      (field z (j-28*↑u.length) v (eval u b)) := by
  induction u generalizing x j b with
  | nil => simpa [eval,run] using h
  | cons a u ih =>
    cases a
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,eval,
      show j-28*↑(u.length+1:Nat)=j-28-28*↑u.length by omega]
    exact ih (one h).2.1

theorem final (h : Fits x j (field z j v b)) :
    Fits (run x (70*v.length)) (j-28*↑v.length)
      (face (j-28*↑v.length) (branch (eval v b)) z) := by
  have h' : Fits x j (field z j (v ++ []) b) := by rw [List.append_nil];exact h
  exact travel h'

theorem at_command (h : Fits x j (field z j (u ++ (t,o) :: v) b)) :
    run x (70*u.length) (j-28*↑u.length-4)=eval u b ∧
    run x (70*u.length) (j-28*↑u.length-14)=o ∧
    run x (70*u.length+20) (j-28*↑u.length-13)=(eval u b ^^ o) := by
  have z := travel h
  have q := pins z false false
  rw [run_add]
  exact ⟨q.1,q.2.1,(one z).1⟩

def override (x : Row) (j : Int) (n : Nat) (d : Bool) :=
  put (run x (70*n+20)) (j-28*↑n-13) d

theorem redirect (h : Fits x j (field z j (u ++ (t,o) :: v) b)) (d : Bool) :
    Fits (run (override x j u.length d) 50) (j-28*↑u.length-28)
      (field z (j-28*↑u.length-28) v (output t (eval u b) (eval u b ^^ d))) := by
  rw [override,run_add]
  exact (one (travel h)).2.2 d

theorem replace_operand (h : Fits x j (field z j (u ++ (t,o) :: v) b)) (e : Bool) :
    Fits (run (put (run x (70*u.length)) (j-28*↑u.length-14) e) 70) (j-28*↑u.length-28)
      (field z (j-28*↑u.length-28) v (output t (eval u b) e)) :=
  (one (operand (travel h) e)).2.1

theorem mark (j : Int) (v : List Job) (b : Bool) :
    run (start j v b) (70*v.length) (j-28*↑v.length-4)=eval v b := by
  have h := final (j:=j) (v:=v) (b:=b) (z:=fun i => decide (i%2=0))
    (x:=start j v b) (fun _ _ => rfl)
  let p := j-28*↑v.length
  change run _ _ (p-4)=_
  rw [h _ (by unfold p;omega),face,if_neg (by unfold p;omega),if_pos (by unfold p;omega),
    show (p-4-(j-28*↑v.length-13)).toNat=9 by unfold p;omega]
  cases eval v b <;> rfl

end Rule30.LampStop.Quint.Twin
