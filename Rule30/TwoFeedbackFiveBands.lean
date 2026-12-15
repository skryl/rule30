import Rule30.TwoFeedbackFiveSchedule

/-!
A disjoint band per input. To generate a band it suffices to load
one isolated instruction on the fixed background. Neither earlier
nor later values, nor the choice of terminator, affect this band.
-/
namespace Rule30.Two.Feedback.Five.Serial
open Recurrent Routing.Op Dwell

abbrev Input := Nat → Bool

def segment (p : Nat) (b : Bool) := b :: List.replicate (pause p) false

def program (f : Input) : Nat → List Bool
  | 0 => []
  | n+1 => program f n ++ segment (position n) (f n)

theorem length (f : Input) (n : Nat) : (program f n).length=position n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [program,List.length_append,ih,segment,List.length_cons,List.length_replicate,position]
    omega

theorem longer (f : Input) {m n : Nat} (h : m≤n) : ∃ v, program f n=program f m++v := by
  induction n with
  | zero =>
    rw [show m=0 by omega]
    exact ⟨[],by simp⟩
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e];exact ⟨[],by simp⟩
    obtain ⟨v,a⟩ := ih (by omega)
    exact ⟨v++segment (position n) (f n),by rw [program,a,List.append_assoc]⟩

theorem repeat_add (n m : Nat) :
    List.replicate (n+m) false=List.replicate n false++List.replicate m false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem earlier (f : Input) (n : Nat) (y : Row) (i : Int) (hi : i < -57*↑(position n)) :
    load (program f n) y i=load (List.replicate (position n) false) y i := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases h : n=0
    · subst n
      have z : position 1=6 := by decide +kernel
      rw [z] at hi
      let r := load (List.replicate 5 false) y
      change slot (f 0) r i=slot false r i
      cases f 0 with
      | false => rfl
      | true =>
        have a := (wire (x:=slot true r) (b:=true) (y:=r) (fun _ _ => rfl)).2 i (by omega)
        rw [toggle,if_neg (by omega)] at a
        exact a
    let u := program f n++[f n]
    let v := List.replicate (position n+1) false
    let g := pause (position n)
    have ul : u.length=position n+1 := by simp [u,length]
    have vl : v.length=position n+1 := List.length_replicate
    have p : 0<position n := Nat.lt_of_lt_of_le (by omega) (enough n)
    have eq : program f (n+1)=u++List.replicate g false := by
      rw [program]
      unfold u
      rw [List.append_assoc];rfl
    have er : List.replicate (position (n+1)) false=v++List.replicate g false := by
      rw [position,repeat_add]
    rw [eq,er,Dwell.append u,Dwell.append v]
    rw [position] at hi
    exact separate (ul.trans vl.symm) (g:=g) (by rw [ul];exact room _ p) y i
      (by rw [ul];exact hi)

def isolated (p : Nat) (b : Bool) := load (List.replicate p false) (slot b profile)

theorem blank (p : Nat) : LeftEq (isolated p false) profile := by
  have e := hold (p+1)
  rw [repeat_add,Dwell.append] at e
  exact e

theorem raw (n : Nat) (b : Bool) : isolated (position n) b (site (position n))=b := by
  let u := List.replicate (position n) false
  have e := address u (slot b profile) (slot false profile)
  simp only [u,List.length_replicate] at e
  change (isolated (position n) b (site (position n)) ^^
    isolated (position n) false (site (position n)))=_ at e
  rw [blank _ _ (by unfold site;omega),clear,
    (wire (b:=b) (y:=profile) (x:=slot b profile) (fun _ _ => rfl)).1,
    (wire (b:=false) (y:=profile) (x:=slot false profile) (fun _ _ => rfl)).1] at e
  simpa using e

def Band (k : Nat) (i : Int) :=
  -57*↑(position (k+1))≤i ∧ i < -57*↑(position k)

theorem here (k : Nat) : Band k (site (position k)) := by
  have h := progress k
  unfold Band site
  omega

theorem band {f : Input} {k : Nat} {i : Int} (y : Row) (a : Band k i) :
    load (program f (k+1)) y i=isolated (position k) (f k) i := by
  rw [program,Dwell.append,earlier f k _ i a.2]
  let p := position k
  let g := pause p
  have r : Pins (load (List.replicate g false) y) (57*g) profile := by
    intro j lo hi
    exact (Dwell.fixed (List.replicate g false) y profile j (by rw [List.length_replicate];omega) hi).trans (hold g j hi)
  have z := preserve (List.replicate p false) (preserve [f k] r)
  rw [List.length_replicate,List.length_singleton] at z
  have h := a.1
  rw [position] at h
  have hi := a.2
  exact z i (by unfold g p;omega) (by omega)

theorem inside {f : Input} {n k : Nat} {i : Int} (y : Row) (h : k<n) (a : Band k i) :
    load (program f n) y i=isolated (position k) (f k) i := by
  obtain ⟨v,e⟩ := longer f (show k+1≤n by omega)
  rw [e,Dwell.append]
  exact band _ a

end Rule30.Two.Feedback.Five.Serial
