import Rule30.TwoReachPool

/-!
A finite CM2 stage proposes a nonempty path. Its penultimate edge
uses the previous physical decrement decision in place of the
operand test. Only table bits and signed unary input tests appear
in the literal strip. The true history is used for specification.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter
open Two
open Two.Paths (Path Edge Place Atom chosen shift history beginAt read flag)
open Two.Ray (Table Label State)
set_option Elab.async false

inductive Result where
  | low | high | bell
  deriving Repr, DecidableEq

def Result.bit : Result → Bool
  | .high => true
  | _ => false

def reply : Paths.Move → Result
  | .decX | .decY => .high
  | .wait => .bell
  | _ => .low

variable {m x y j : Nat} {a : Place m} {s : State m} {w : Path m}

def actual (p : Table m) (s : State m) (j : Nat) :=
  reply (chosen p (iterateSource (Two.step p) s j)).1
def before (p : Table m) (s : State m) : Nat → Result
  | 0 => .low
  | j+1 => actual p s j

theorem actual_bell (p : Table m) (s : State m) (j : Nat) :
    actual p s j=.bell ↔ stopped p (iterateSource (Two.step p) s j) := by
  unfold actual stopped chosen
  generalize iterateSource (Two.step p) s j=t
  cases p t.pc <;> by_cases a : t.x=0 <;> by_cases b : t.y=0 <;> simp [reply,a,b]

structure Proposal (m : Nat) where
  need : Bool
  strip : List (Atom m)
  out : Result
  deriving Repr

def build (a : Place m) : Path m → Proposal m
  | [] => ⟨false,[],.low⟩
  | [e] => ⟨false,[.entry a.pc e,flag a e.1],reply e.1⟩
  | [e,f] => ⟨(reply e.1).bit,
      [.entry a.pc e,.entry e.2 f,flag (shift a e) f.1],reply f.1⟩
  | e::f::g::u =>
      let r := build (shift a e) (f::g::u)
      {r with strip := .entry a.pc e :: flag a e.1 :: r.strip}

def OK (v : Atom m → Bool) (b : Bool) (d : Proposal m) :=
  d.need=b ∧ d.strip.all v=true

theorem borrowed (p : Table m) (s : State m) (e : Edge m) :
    ((reply e.1).bit=(reply (chosen p s).1).bit ∧ Paths.lookup p s.pc e=true)
      ↔ e=chosen p s := by
  rcases e with ⟨d,q⟩
  unfold Paths.lookup chosen
  cases p s.pc <;> cases d <;>
    by_cases a : s.x=0 <;> by_cases b : s.y=0 <;> simp [reply,Result.bit,a,b]

theorem entry (p : Table m) (x y : Nat) (q : Label m) (e : Edge m) :
    read p x y (.entry q e)=Paths.lookup p q e := rfl

theorem valid (p : Table m) (g : Paths.Realizes a s x y) (l : w.length=j+1) :
    OK (read p x y) (before p s j).bit (build a w) ↔ w=history p s (j+1) := by
  induction j generalizing w a s with
  | zero =>
    cases w with
    | nil => contradiction
    | cons e w =>
      have h : w=[] := List.length_eq_zero_iff.mp (by simpa using l)
      subst w
      simp only [build,OK,before,Result.bit,List.all_cons,List.all_nil,
        Bool.and_true,true_and,Bool.and_eq_true,entry,g.valid,history,
        List.cons.injEq,and_true]
  | succ j ih =>
    rcases w with _|⟨e,_|⟨f,w⟩⟩ <;> try simp at l
    cases w with
    | nil =>
      have z : j=0 := by simp at l;omega
      subst j
      rw [build,OK]
      simp only [before,actual,List.length_nil,iterateSource,List.all_cons,List.all_nil,
        Bool.and_true,Bool.and_eq_true,entry,g.1,history,
        List.cons.injEq,and_true]
      rw [← and_assoc,borrowed]
      by_cases h : e=chosen p s
      · subst e
        have r := g.after p
        simp only [true_and]
        exact r.valid p f
      simp [h]
    | cons k w =>
      rw [build,OK]
      rw [List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,
        entry,← and_assoc (a:=Paths.lookup p a.pc e=true),g.valid,history,List.cons.injEq]
      by_cases h : e=chosen p s
      · subst e
        simp only [true_and]
        subst j
        exact ih (w:=f::k::w) (g.after p) rfl
      simp [h]

theorem selected (p : Table m) (s : State m) (a : Place m) (j : Nat) :
    (build a (history p s (j+1))).out=actual p s j := by
  induction j generalizing a s with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (build (shift a (chosen p s)) (history p (Two.step p s) (j+1+1))).out=_
      exact ih _ _

def finish (a : Place m) (w : Path m) := w.foldl shift a

theorem position (p : Table m) (g : Paths.Realizes a s x y) (j : Nat) :
    Paths.Realizes (finish a (history p s j)) (iterateSource (Two.step p) s j) x y := by
  induction j generalizing s a with
  | zero => exact g
  | succ j ih => exact ih (g.after p)

end Rule30.ForwardLoom.Bobbin.Relay.Counter
