import Rule30.TwoRayStored

/-!
Run the same chronological transfer with the embedded finite table.
Only the initial header width changes. Raw observations after its
fixed initial part still have strictly increasing dates.
-/
namespace Rule30.Two.Ray.Stored
open Arithmetic
variable {m : Nat}

def front (p : Table m) (z : Row) (x : Bool) :=
  feed (p (pc z m)) x (fun j => bead m z x 0 && bead m z x j) 0

def control (p : Table m) (z : Row) : Stream.Control m :=
  ⟨p (pc z m),choose p z,front p z⟩

def emit (u : Stream.Control m) (t : Nat) (x : Bool) : Tape
  | 0 => u.front x
  | i+1 =>
    let j := place m (index m x (i+1))
    let a := Hunt.source t j
    emit u t x i && bead m (bank a) x (Stream.fromSlot u.op x i)

def wire (p : Table m) (t : Nat) :=
  let u := control p (bank t)
  insert p (pack p u.following (emit u t true) (emit u t false))

def complete (u : Stream.Control m) (t i : Nat) :=
  !(emit u t true i || emit u t false i)

def width (p : Table m) (t : Nat) :=
  8+m+2*Odometer.first (complete (control p (bank t)) t) (t+2)+ROM.length m

theorem source_pos (op : Instr (Label m)) (x : Bool) (i : Nat) :
    place m (index m x (Stream.fromSlot op x i))≤place m (index m x (i+1))+2 := by
  have h := Stream.nearby op x i
  have d : 7≤index m x (i+1) := by rw [index];omega
  unfold place
  rw [if_neg (by omega : ¬index m x (i+1)<7)]
  split <;> omega

variable {p : Table m} {c : State m} {t : Nat}

private theorem first_two (h : Ready p c t) (x : Bool) (i : Nat) (l : i≤1) :
    (bead m (bank t) x 0 && bead m (bank t) x i)=unary (count c x) i := by
  rw [h.bit x (Nat.zero_le _)]
  by_cases a : 0<count c x
  · rw [h.bit x (by omega : i≤count c x),unary,decide_eq_true a,Bool.true_and]
  rw [unary,unary,decide_eq_false a,Bool.false_and,decide_eq_false (by omega)]

theorem Ready.front (h : Ready p c t) (x : Bool) :
    Stored.front p (bank t) x=unary (count (step p c) x) 0 := by
  have eq : Stored.front p (bank t) x=feed (p c.pc) x (unary (count c x)) 0 := by
    rw [Stored.front,h.label]
    cases p c.pc <;> cases x <;> simp only [feed,pop,push,
      first_two h _ 1 (by decide),first_two h _ 0 (by decide)]
  rw [eq,step]
  cases p c.pc <;> cases x <;> simp only [feed,count,Bool.false_eq_true,if_false,
    if_true,push_unary,pop_unary]
  all_goals split <;> simp_all only [Nat.zero_sub]

theorem emitted (h : Ready p c t) (x : Bool) :
    emit (control p (bank t)) t x=unary (count (step p c) x) := by
  funext i
  induction i with
  | zero => exact h.front x
  | succ i ih =>
    rw [emit,ih]
    by_cases l : i<count (step p c) x
    · obtain ⟨a,b⟩ := Stream.source p c x i l
      have g := source_pos (p c.pc) x i
      have e := h.bit x a
      unfold bead at e
      simp only [control,h.label,bead,Hunt.same _ _ _ g,Stream.echo _ _ _ g,
        e,unary,decide_eq_true l,Bool.true_and,decide_eq_decide]
      exact b
    simp only [unary,decide_eq_false l,decide_eq_false
      (show ¬i+1<count (step p c) x by omega),Bool.false_and]

theorem wired (h : Ready p c t) : wire p t=insert p (code p (step p c)) := by
  rw [wire]
  simp only [emitted h]
  change insert p (pack p (choose p (bank t)) _ _)=_
  rw [h.choose]
  rfl

theorem stop_at (h : Ready p c t) (i : Nat) :
    complete (control p (bank t)) t i=true ↔ max (step p c).x (step p c).y≤i := by
  simp [complete,emitted h,count,unary]
  omega

theorem width_eq (h : Ready p c t) : width p t=room (step p c) := by
  let n := max (step p c).x (step p c).y
  let f := complete (control p (bank t)) t
  have a : n≤t+2 := by
    have ax : c.x≤t+1 := h.length true
    have ay : c.y≤t+1 := h.length false
    unfold n
    rw [step]
    cases p c.pc <;> simp only <;> first | omega | split <;> simp only <;> omega
  have b : Odometer.first f (t+2)=n := by
    obtain ⟨d,l,q⟩ := Odometer.first_spec f (t+2)
    by_cases y : n<Odometer.first f (t+2)
    · have u : f n=false := l _ y
      have e : f n=true := (stop_at h _).mpr (Nat.le_refl n)
      rw [e] at u
      contradiction
    by_cases u : n≤Odometer.first f (t+2)
    · omega
    have := q (Bool.eq_false_iff.mpr fun e => u ((stop_at h _).mp e))
    omega
  exact congrArg (fun i => 8+m+2*i+ROM.length m) b

end Rule30.Two.Ray.Stored
