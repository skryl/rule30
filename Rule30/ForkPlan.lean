import Rule30.MotionDriver

/-!
Interleaved left shifts and clock ticks. A shift absorbs one known
cell of the controller into the data window without taking time.
-/
namespace Rule30.Fork
open Motion Center.Cycle

inductive Op
  | tick (command response : Bool)
  | take (bit : Bool)

open Op

def load (y : Tape) : List Op → Tape
  | [] => y
  | .tick a b::u => code (load y u) [(a,b)]
  | .take b::u => push b (load y u)

def test (w : Nat) : List Op → Nat
  | [] => w
  | .tick a b::u => scan 13 (test w u) [(a,b)]
  | .take b::u => pin b (test w u)

def duration : List Op → Nat
  | [] => 0
  | .tick _ _::u => 1+duration u
  | .take _::u => duration u

def width : List Op → Nat
  | [] => 0
  | .tick _ _::u => width u
  | .take _::u => 1+width u

theorem execute {x : Row} {j : Int} {u : List Op} {y : Tape} {w : Nat}
    (p : Left x j (load y u)) (r : Member x j 13 (test w u)) :
    Left (run x (duration u)) (j-width u) y ∧
    Member (run x (duration u)) (j-width u) 13 w := by
  induction u generalizing x j with
  | nil => simpa [width,duration,run] using And.intro p r
  | cons o u ih =>
    cases o with
    | tick a b =>
      rw [load] at p
      rw [test] at r
      obtain ⟨l,h⟩ := p.execute (by decide : 0<13) r
      rw [width,duration,run_add]
      exact ih l h
    | take b =>
      rw [load] at p
      rw [test] at r
      rw [width,duration,show j-↑(1+width u:Nat)=j-1-width u by omega]
      exact ih p.drop (p.unshift r)

def compile : List Op → FiniteDriver.Machine
  | [] => FiniteDriver.Machine.identity
  | .tick a b::u => (MotionDriver.shift (a,b)).comp (compile u)
  | .take b::u => (FiniteDriver.Machine.latch b).comp (compile u)

theorem compile_ok (u : List Op) (y : Tape) : (compile u).run y=load y u := by
  induction u with
  | nil => rfl
  | cons o u ih =>
    cases o with
    | tick a b => rw [compile,FiniteDriver.Machine.combine,MotionDriver.shift_ok,ih]; rfl
    | take b =>
      rw [compile,FiniteDriver.Machine.combine,ih]
      funext i
      cases i <;> rfl

/- Any finite inverse command fixes exactly as many controller bits
as there are ticks. The remainder can always be decoded. -/
open FastReturn (Agree)

def decode (v : Tape) (q : Bool×Bool) (n : Nat) :=
  localRule (v (n+1)) (v n) (if n=0 then q.2 else v (n-1))

theorem decode_ok (v : Tape) (q : Bool×Bool) (h : v 0=q.1) :
    code (decode v q) [q]=v := by
  funext n
  have e : (Latched.pairs (decode v q) q n).1=v n ∧
      (Latched.pairs (decode v q) q n).2=(if n=0 then q.2 else v (n-1)) := by
    induction n with
    | zero => exact ⟨h.symm,rfl⟩
    | succ n ih =>
      rw [Latched.pairs]
      refine ⟨?_,ih.1⟩
      change localRule (decode v q n) _ _=_
      rw [decode,localRule,localRule,ih.1,ih.2]
      simp [Bool.xor_assoc]
  exact e.1

theorem decode_code (v : Tape) (q : Bool×Bool) : decode (code v [q]) q=v := by
  funext n
  have e : (Latched.pairs v q n).2=
      (if n=0 then q.2 else (Latched.pairs v q (n-1)).1) := by
    cases n <;> rfl
  change localRule (Latched.pairs v q (n+1)).1 (Latched.pairs v q n).1
    (if n=0 then q.2 else (Latched.pairs v q (n-1)).1)=v n
  rw [←e,Latched.pairs]
  change localRule (localRule _ _ _) _ _ = _
  simp [localRule,Bool.xor_assoc]

theorem expand {v y : Tape} {qs : Script} (p : Agree v (code y qs) qs.length) :
    ∃ z, v=code z qs := by
  induction qs generalizing v with
  | nil => exact ⟨v,rfl⟩
  | cons q qs ih =>
    have head : v 0=q.1 := p _ (by simp)
    have h : Agree (decode v q) (code y qs) qs.length := by
      rw [←decode_code (code y qs) q]
      intro i hi
      rw [decode,decode,p _ (by simp [hi]),p _ (by simp;omega),p _ (by simp;omega)]
      rfl
    obtain ⟨z,e⟩ := ih h
    refine ⟨z,?_⟩
    exact (decode_ok v q head).symm.trans (congrArg (fun t => code t [q]) e)

end Rule30.Fork
