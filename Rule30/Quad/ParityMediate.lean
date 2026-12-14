import Rule30.Quad.ParityLink

/-!
The site-8 transfer occurs in at least one of every two consecutive
visits. Restoring just the second value returns the original read
and detector result. The first difference still travels to the right.
-/
namespace Rule30.Quad.Parity.Choice.Link
open Compact (AtRead processor alarm)
open Station (Ready)
open Fresh (assign)

variable {x : Row} {d k t a n : Nat} {b i : Bool}

private theorem same (x : Row) : assign x 8 (x 8)=x := by
  funext j
  simp [assign]
  rintro rfl
  rfl

theorem Receiver.replace (h : Receiver x d i b) (v : Bool) :
    AtRead (run (assign x 8 v) d) ∧ run (assign x 8 v) d 1=(b ^^ (i ^^ v)) := by
  by_cases e : i=v
  · rw [←e,←h.data,same]
    simpa using And.intro h.read h.result
  have c : v=(!x 8) := by rw [h.data];cases i <;> cases v <;> simp_all
  rw [c,show assign x 8 (!x 8)=toggle x 8 by rfl,h.data]
  exact ⟨h.changed,by rw [h.opposite];cases i <;> cases b <;> rfl⟩

theorem Chain.input (h : Chain x k d b) (v : Bool) :
    Receiver (run (assign x 8 v) k) d (x 8 ^^ v) (b ^^ (x 8 ^^ v)) := by
  by_cases e : x 8=v
  · rw [←e,same];simpa using h.original
  have c : v=(!x 8) := by cases q : x 8 <;> cases v <;> simp_all
  rw [c,show assign x 8 (!x 8)=toggle x 8 by rfl]
  have z : (x 8 ^^ !x 8)=true := by cases x 8 <;> rfl
  rw [z]
  simpa using h.flipped

theorem Chain.mediate (h : Chain x k d b) (p q : Bool) :
    let y := run (assign x 8 p) k
    y 8=(x 8 ^^ p) ∧
    run y d 1=(b ^^ (x 8 ^^ p)) ∧
    run (assign y 8 q) d 1=(b ^^ q) ∧
    (alarm.fires (run (assign y 8 q) d) ↔ (b ^^ q)=true) ∧
    Ready (run (assign y 8 q) (d+237)) processor (!(b ^^ q)) := by
  have u := h.input p
  have r := u.replace q
  have c (w : Bool) : ((b ^^ w) ^^ (w ^^ q))=(b ^^ q) := by
    cases w <;> cases b <;> cases q <;> rfl
  rw [c] at r
  refine ⟨u.data,u.result,r.2,?_,?_⟩
  · rw [Compact.fires,and_iff_right r.1.marker,r.2]
  have v := finish r.1
  rw [←run_add,r.2] at v
  exact v

theorem retained (x : Row) (pos : 0<k) (q : Bool) (m : Nat) :
    Rightmost (run x (k+m))
      (run (assign (run (toggle x 8) k) 8 q) m) (8+↑(k+m)) := by
  have r : Rightmost x (toggle x 8) 8 := by
    constructor
    · simp [toggle,assign]
    intro j hj
    rw [toggle,assign,if_neg (by omega)]
  have z := r.after k
  have v : Rightmost (run x k) (assign (run (toggle x 8) k) 8 q) (8+↑k) := by
    constructor
    · rw [assign,if_neg (by omega)];exact z.1
    intro j hj
    rw [assign,if_neg (by omega)]
    exact z.2 j hj
  rw [run_add,Int.natCast_add,←Int.add_assoc]
  exact v.after m

theorem Contact.shift (a : Nat) (h : Contact (run x a) t k d b) :
    Contact x (a+t) k d b := by
  obtain ⟨le,q⟩ := h
  rw [←run_add,show a+(t-(k+d))=a+t-(k+d) by omega] at q
  exact ⟨by omega,q⟩

def Linked (x : Row) (t : Nat) :=
  Contact x t 1 11 true ∨ Contact x t 2 11 true ∨ Contact x t 2 7 false

theorem positive (r : alarm.fires (run (seed a) (date (n+1)))) :
    Linked (seed a) (date (n+1)) := by
  rw [show date (n+1)=n*272+238+35 by unfold date;omega] at r ⊢
  rw [run_add] at r
  rcases firing (signal a n).2.2 r with q|q
  · exact Or.inl (Contact.shift _ q)
  exact Or.inr (Or.inl (Contact.shift _ q))

theorem following (p : Parity.quiet a n) : Linked (seed a) (date (n+1)) := by
  by_cases r : alarm.fires (run (seed a) (date (n+1)))
  · exact positive r
  rw [show date (n+1)=n*272+254+19 by unfold date;omega] at r ⊢
  rw [run_add] at r
  exact Or.inr (Or.inr (Contact.shift _ (quiet (transfer p).1 r)))

theorem recurrent (a n : Nat) :
    Linked (seed a) (date (n+1)) ∨ Linked (seed a) (date (n+2)) := by
  by_cases p : alarm.fires (run (seed a) (date (n+1)))
  · exact Or.inl (positive p)
  exact Or.inr (following p)

theorem joint (a n : Nat) :
    ∃ m : Nat, (m=n+1 ∨ m=n+2) ∧
      TwoValues (seed a) (date m) ∧ Linked (seed a) (date m) := by
  by_cases p : alarm.fires (run (seed a) (date (n+1)))
  · exact ⟨n+1,Or.inl rfl,(Choice.positive p).values,positive p⟩
  exact ⟨n+2,Or.inr rfl,(Choice.following p).values,following p⟩

end Rule30.Quad.Parity.Choice.Link
