import Rule30.CompassFourComplete

/-!
One round may be composed with itself symbolically. Every squaring
fixes another input, so all four data bits must return within sixteen
rounds. This bound does not apply to rays on the left of the register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four
open Ruler

/-- Two operations collapsed to one key, in execution order. -/
def Program.thenDo (p q : Program) : Program where
  d := p.d ^^ q.d
  b d := p.b d ^^ q.b (d ^^ p.d)
  a d b := p.a d b ^^ q.a (d ^^ p.d) (b ^^ p.b d)
  c d b a := p.c d b a ^^ q.c (d ^^ p.d) (b ^^ p.b d) (a ^^ p.a d b)

theorem Program.thenDo_apply (p q : Program) (s : State) :
    (p.thenDo q).apply s=q.apply (p.apply s) := by
  simp [thenDo,apply,Bool.xor_assoc]

def Program.square (p : Program) := p.thenDo p

theorem Program.power (p : Program) (s : State) :
    p.square.square.square.square.apply s=s := by
  have d (q : Program) : q.square.d=false := by simp [square,thenDo]
  have b (q : Program) (x : Bool) : q.square.square.b x=false := by
    change (q.square.b x ^^ q.square.b (x ^^ q.square.d))=false
    simp [d]
  have a (q : Program) (x y : Bool) : q.square.square.square.a x y=false := by
    change (q.square.square.a x y ^^ q.square.square.a (x ^^ q.square.square.d)
      (y ^^ q.square.square.b x))=false
    simp [d,b]
  have c (x y z : Bool) : p.square.square.square.square.c x y z=false := by
    let r := p.square.square.square
    change (r.c x y z ^^ r.c (x ^^ r.d) (y ^^ r.b x) (z ^^ r.a x y))=false
    simp [r,d,b,a]
  simp [apply,d,b,a,c]

theorem orbit.add (k : Key) (s : State) (n m : Nat) :
    orbit k s (n+m)=orbit k (orbit k s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,orbit,orbit,ih]

theorem period (k : Key) (s : State) : orbit k s 16=s := by
  let p := recover (act k)
  have yes : act k=p.apply := by
    have h := p.correct
    rw [show p.compile=k from recover.key k] at h
    exact h
  have two (u : State) : orbit k u 2=p.square.apply u := by
    rw [Program.square,Program.thenDo_apply]
    simp only [orbit,yes]
  have sq (q : Program) (u : State) : q.square.apply u=q.apply (q.apply u) :=
    q.thenDo_apply q u
  have four (u : State) : orbit k u 4=p.square.square.apply u := by
    rw [show 4=2+2 by decide,orbit.add,two,two,sq p.square]
  have eight (u : State) : orbit k u 8=p.square.square.square.apply u := by
    rw [show 8=4+4 by decide,orbit.add,four,four,sq p.square.square]
  rw [show 16=8+8 by decide,orbit.add,eight,eight,← Program.thenDo_apply]
  exact p.power s

theorem Ready.returned {k : Key} {s : State} {x : Row} (h : Ready x k s) (t : Nat) :
    ∀ j≥0, frame x (8192+t) j=frame x t j := by
  rw [add]
  apply same
  intro j hj
  have q := h.forever 16
  rw [period] at q
  simpa only [Int.toNat_of_nonneg hj] using (q j.toNat).trans (h j.toNat).symm

end Rule30.Rotor.Front.Pair.Compass.Four
