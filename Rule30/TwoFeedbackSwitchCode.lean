import Rule30.TwoFeedbackSwitchGate

/-!
A top word fixes both positive Y levels. Two different top words
distinguish an active lap from the exit. Every low transfer also
starts with an exchange slot, including all sixteen exit predicates.
-/
namespace Rule30.Two.Feedback.Control.Switch
open Wall (detector)
open Recurrent (frame)

def mark : Word → Option Bool
  | 0::b::c::_ => some (Boundary.zero b c)
  | _ => none

def top (last : Bool) : Word :=
  if last then [0,0,1,0,0,1] else [0,1,1,0,0,0]

def raise (l : Level) : Level := if low l then 1 else 2

theorem top_eval (z : Bool) (l : Level) :
    eval (top z) l=raise l ∧ raise (raise l)=raise l ∧ positive (raise l)=true := by
  decide +revert +kernel

private def final_table : Array Word := #[
  [0,0,1,1,2,2,0], [0,0,1,0,2,2,0], [0,1,0,0,0,2,0], [0,0,2,0,0,2,0],
  [0,0,1,0,0,2,0], [0,0,1,1,0,2,0], [0,2,0,0,0,0,0], [0,1,0,0,2,2,0],
  [0,1,2,0,2,2,0], [0,2,0,0,0,2,0], [0,1,0,0,1,2,0], [0,0,1,2,0,2,0],
  [0,0,2,0,2,2,0], [0,1,0,2,0,2,0], [0,0,1,0,1,2,0], [0,0,1,0,0,2,1]]

def final (g : Level → Bool) :=
  final_table[(g 0).toNat+2*(g 1).toNat+4*(g 2).toNat+8*(g 3).toNat]!

private def table (a b c d : Bool) (i : Level) : Bool := [a,b,c,d][i.val]!

theorem final_ok (g : Level → Bool) (v : Word) :
    (final g).length=7 ∧ mark (final g++v)=some true ∧
    ∀ i, eval (final g) i=pair false (g i) := by
  have b : ∀ a b c d : Bool, let f := table a b c d
      (final f).length=7 ∧ mark (final f++v)=some true ∧
      ∀ i, eval (final f) i=pair false (f i) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;>
      exact ⟨rfl,rfl,by intro i;revert i;decide +kernel⟩
  have e : table (g 0) (g 1) (g 2) (g 3)=g := by
    funext i
    have u : ∀ i : Level, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
    rcases u i with rfl|rfl|rfl|rfl <;> rfl
  have t := b (g 0) (g 1) (g 2) (g 3)
  rw [e] at t
  exact t

variable {Q : Type} (p : Schedule Q)

def finish (q : Q) : Nat → Word
  | 0 => final (fun i => !p.accept q i)
  | h+1 => top true ++ finish q h

def code (q : Q) (h : Nat) : Word :=
  if h=0 then [0,0,0,0]++p.word q else top false

def send (q : Q) (h : Nat) (l : Level) := if h=0 then p.transfer q l else raise l

def trace (q : Q) : Nat → Nat → Word
  | 0,h => finish p q h
  | x+1,h => code p q h++trace (p.next q) x (h-1)

def result (q : Q) (h : Nat) (l : Level) : Nat → Bool
  | 0 => p.accept q (if h=0 then l else raise l)
  | x+1 => result (p.next q) (h-1) (send p q h l) x

theorem code_ok (q : Q) (h : Nat) (l : Level) :
    3≤(code p q h).length ∧ (code p q h).length≤11 ∧
      eval (code p q h) l=send p q h l := by
  unfold code send
  split
  · have u : ∀ l, eval [0,0,0,0] l=l := by decide
    obtain ⟨a,b,_,g⟩ := compiler (p.valid q)
    rw [Schedule.word,List.length_append,compose,g,u]
    exact ⟨by simp;omega,by simp;omega,rfl⟩
  exact ⟨by decide,by decide,(top_eval _ _).1⟩

theorem marked (q : Q) (x h : Nat) :
    mark (trace p q x h)=some (decide (x=0)) := by
  cases x <;> cases h
  · have b := (final_ok (fun i => !p.accept q i) []).2.1
    rw [List.append_nil] at b
    exact b
  · rfl
  · rfl
  · rfl

theorem length (q : Q) (x h : Nat) :
    3*max x h+7≤(trace p q x h).length ∧ (trace p q x h).length≤11*x+6*h+7 := by
  induction x generalizing q h with
  | zero =>
    rw [trace]
    induction h with
    | zero => rw [finish,(final_ok _ []).1];decide
    | succ h ih =>
      rw [finish,List.length_append,show (top true).length=6 by rfl]
      omega
  | succ x ih =>
    obtain ⟨u,v,_⟩ := code_ok p q h 0
    have a := ih (p.next q) (h-1)
    rw [trace,List.length_append]
    omega

theorem output (q : Q) (x h : Nat) (l : Level) :
    eval (trace p q x h) l=pair false (!result p q h l x) := by
  induction x generalizing q h l with
  | zero =>
    rw [trace,result]
    induction h generalizing l with
    | zero => exact (final_ok (fun i => !p.accept q i) []).2.2 _
    | succ h ih =>
      rw [finish,compose,(top_eval _ _).1,ih]
      split
      · simp
      simp [(top_eval false _).2.1]
  | succ x ih => rw [trace,compose,(code_ok _ _ _ _).2.2,ih,result]

theorem alarm {r : Row} {q : Q} {x h d : Nat} {l : Level}
    (a : Live r (trace p q x h) l d) (t : Nat) :
    detector.fires (run (board r (trace p q x h) d) t) ↔
      t=13*distance (trace p q x h) d+4 ∧ result p q h l x=true := by
  have u : low (eval (trace p q x h) l)=false := by rw [output,(read_bits _ _).1]
  have e : ∀ b : Bool, pair false (!b)=0 ↔ b=true := by decide
  rw [a.alarm u,output,e]

theorem quiet {r : Row} {q : Q} {x h d t : Nat} {l : Level}
    (a : Live r (trace p q x h) l d) (b : t≤546*(trace p q x h).length) :
    ¬detector.fires (run (board r (trace p q x h) d) t) := by
  rw [alarm p a,distance]
  omega

theorem transition {r : Row} {q : Q} {x h d : Nat} {l : Level}
    (a : Live r (trace p q (x+1) h) l d) :
    Live (frame r (42*(code p q h).length)) (trace p (p.next q) x (h-1)) (send p q h l) d ∧
    run (board r (trace p q (x+1) h) d) (546*(code p q h).length)=
      board (frame r (42*(code p q h).length)) (trace p (p.next q) x (h-1)) d := by
  rw [trace] at a ⊢
  have u := a.visit
  rw [(code_ok _ _ _ _).2.2] at u
  exact u

theorem head (q : Q) (x h : Nat) :
    ∃ b c v, trace p q x h=0::b::c::v ∧ Boundary.zero b c=decide (x=0) := by
  have u := marked p q x h
  have t := length p q x h
  generalize trace p q x h=w at u t ⊢
  match w with
  | i::j::k::v =>
    have g : ∀ i : Letter, i=0 ∨ i=1 ∨ i=2 := by decide
    rcases g i with rfl|rfl|rfl
    · exact ⟨j,k,v,rfl,Option.some.inj u⟩
    · contradiction
    · contradiction
  | [] | [_] | [_,_] => simp at t

end Rule30.Two.Feedback.Control.Switch
