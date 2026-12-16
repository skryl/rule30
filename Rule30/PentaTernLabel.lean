import Rule30.PentaTernBank

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}

/-- The producing phase is carried on a label to keep each output
predicate a conjunction of one phase and one membership test. -/
abbrev Label (Q : Type) := Bool × Token Q
abbrev Slot (Q : Type) := Option (Label Q)
abbrev Tape (Q : Type) := List (Slot Q)

def alphabet (n : Nat) : List (Label (Fin n)) :=
  (Counter.alphabet n).flatMap fun a =>
    [(false,.base a),(true,.base a),(false,.relay a),(true,.relay a),
     (false,.clear a),(true,.clear a)]

theorem all (n : Nat) : Covers (alphabet n) := by
  rintro ⟨r,t⟩
  cases t with
  | base a | relay a | clear a =>
    refine List.mem_flatMap.mpr ⟨a,Counter.member a,?_⟩
    cases r <;> simp

def probe (p : Program Q) (i : Nat) : Bank (Label Q) := fun k =>
  ⟨k.1,fun z => decide ((Triad.emit p k.1 z.2)[i]?=some k.2)⟩

def judge (p : Program Q) : Probe (Label Q) := ⟨false,fun z => Triad.alert p z.2⟩
def turn (p : Program Q) (z : Label Q) := Triad.toggle p z.2

def put (p : Program Q) (q : Bool) (a : Slot Q) :=
  a.elim [] (fun t => Triad.emit p q t.2)

def child (p : Program Q) (q : Bool) (a : Slot Q) (i : Nat) : Slot Q :=
  (put p q a)[i]?.map (q,·)


def next (p : Program Q) (q : Bool) (a : Slot Q) := xor q (a.elim false (turn p))
def alarm (p : Program Q) (q : Bool) (a : Slot Q) :=
  a.elim false (fun t => Triad.alert p t.2 && !q)

omit [DecidableEq Q] in
theorem marked (p : Program Q) (a : Slot Q) (q : Bool) :
    answer (judge p) q a=alarm p q a := by
  cases a <;> cases q <;> simp [answer,judge,alarm]

theorem selects (p : Program Q) (a : Slot Q) (q : Bool) (i : Nat) (k : Label Q) :
    answer (probe p i k) q a=bit (child p q a i) k := by
  obtain ⟨r,t⟩ := k
  cases a with
  | none => simp [answer,probe,bit,child,put]
  | some v =>
    simp only [answer,probe,bit,child,put,Option.elim_some]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    by_cases f : q=r
    · subst r
      cases (Triad.emit p q v.2)[i]? <;> simp
    cases (Triad.emit p q v.2)[i]? <;> simp [f]


end Rule30.Penta.Tern
