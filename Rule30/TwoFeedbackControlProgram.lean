import Rule30.TwoFeedbackControl

/-!
Every compiled program runs with the same packet format and returns
the entire unread tape. The first zero signal can be inverted in
isolation. This changes the input high bit seen by the program.
-/
namespace Rule30.Two.Feedback.Control
open Recurrent Recurrent.Line

theorem append (u v : Word) (y : Row) : load (u++v) y=load u (load v y) := by
  induction u with
  | nil => rfl
  | cons q u ih => rw [List.cons_append,load,ih,load]

theorem compose (u v : Word) (l : Level) : eval (u++v) l=eval v (eval u l) := by
  induction u generalizing l with
  | nil => rfl
  | cons q u ih => rw [List.cons_append,eval,ih,eval]

def during (r : Row) (e : Bool) (n : Nat) := frame (resume (branch r e)) (42*(n-1))

theorem ordinary_run (r : Row) {n : Nat} (h : 0<n) : during r false n=frame r (42*n) := by
  rw [during,ordinary,← frame_add,show 42+42*(n-1)=42*n by omega]

theorem physical (r : Row) (e : Bool) {n : Nat} (h : 0<n) (i : Int) :
    during r e n i=run (branch r e) (546*n-1) (i-252*n) := by
  unfold during frame resume
  rw [translate,← run_add]
  congr 1 <;> omega

variable {r y : Row} {u v : Word} {l : Level}

theorem Holds.execute (a : Holds r (u++v) y l) :
    Holds (frame r (42*u.length)) v y (eval u l) := by
  induction u generalizing r l with
  | nil => rw [List.length_nil,Nat.mul_zero,frame_zero];exact a
  | cons q u ih =>
    rw [List.cons_append] at a
    rw [List.length_cons,show 42*(u.length+1)=42+42*u.length by omega,frame_add,eval]
    exact ih a.next

theorem Holds.changed (a : Holds r (u++v) y l) (h : 0<u.length) (e : Bool) :
    Holds (during r e u.length) v y (eval u (change l e)) := by
  cases u with
  | nil => cases h
  | cons q u =>
    rw [List.cons_append] at a
    exact (a.feedback e).execute

variable {f : Level → Level}

theorem Holds.program (a : Holds r (compile f++v) y l) (h : Allowed f) (e : Bool) :
    Holds (during r e (compile f).length) v y (f (change l e)) := by
  have p := a.changed (compiler h).1 e
  rw [(compiler h).2.2.2] at p
  exact p

theorem Holds.ordinary_program (a : Holds r (compile f++v) y l) (h : Allowed f) :
    Holds (frame r (42*(compile f).length)) v y (f l) := by
  have p := a.execute
  rw [(compiler h).2.2.2] at p
  exact p

variable {b : Bool} {g : Level → Bool}

/-- The next low bit is prescribed and the high bit is an arbitrary
Boolean function of the two input bits. All such transitions take
3276 ticks. Setting the zero wire to its complement after one tick
complements the high input bit as seen by this function. -/
theorem Holds.conditional (a : Holds r (compile (classify b g)++v) y l) (e : Bool) :
    Holds (during r e 6) v y (pair b (g (change l e))) ∧
    during r e 6 40=b ∧ during r e 6 77=g (change l e) := by
  have p := a.program (available b g) e
  rw [(uniform b g).1] at p
  obtain ⟨d,t,_⟩ := p.read
  exact ⟨p,d.trans (read_bits _ _).1,t.trans (read_bits _ _).2⟩

theorem Holds.predicate (a : Holds r (compile (classify b g)++v) y l) :
    run r 1 72=decide (l=0) ∧ run r 3276 (-1472)=b ∧ run r 3276 (-1435)=g l := by
  have p := a.conditional false
  rw [ordinary_run _ (by decide)] at p
  exact ⟨a.read.2.2,p.2⟩

/-- At any slot of an arbitrary tape the current zero pulse can be
changed. This formula gives the resulting complete packet and tape. -/
theorem Holds.interrupt {w : Word} (a : Holds r (u++(v++w)) y l) (h : 0<v.length) (e : Bool) :
    run r (546*u.length+1) (72-252*u.length)=decide (eval u l=0) ∧
    Holds (during (frame r (42*u.length)) e v.length) w y (eval v (change (eval u l) e)) := by
  have p := a.execute
  have g := p.read.2.2
  unfold frame at g
  rw [translate,← run_add] at g
  refine ⟨?_,p.changed h e⟩
  rw [← g]
  congr 1 <;> omega

end Rule30.Two.Feedback.Control
