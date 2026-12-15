import Rule30.TwoFeedbackBoundary

/-!
Both counters may be arbitrarily large. The bottom four values of
Y share the same incoming tape. For larger Y, store h=Y-3 identical
unary tokens in front of level 3. Each high transfer decrements h
and leaves the level at 3. Every control boundary has literal tests
of X, h and Y.
-/
namespace Rule30.Two.Feedback.Control.Boundary
open Recurrent Recurrent.Line Wall

def cap (y : Nat) : Level := ⟨min y 3,by omega⟩
def legal (h : Nat) (l : Level) := h=0 ∨ l=3
def value (h : Nat) (l : Level) := h+l.val
def raise (l : Level) : Level := if high l then 3 else 1

theorem split_y (y : Nat) : legal (y-3) (cap y) ∧ value (y-3) (cap y)=y := by
  unfold legal value cap
  by_cases e : y≤3
  · exact ⟨Or.inl (by omega),by simp <;> omega⟩
  exact ⟨Or.inr (Fin.ext (by simp <;> omega)),by simp <;> omega⟩

theorem cap_value {h : Nat} {l : Level} (a : legal h l) :
    cap (value h l)=l ∧ (value h l=0 ↔ l=0) := by
  rcases a with rfl|rfl
  · unfold value cap
    simp [Nat.min_eq_left (show l.val≤3 by omega)]
    exact ⟨fun e => Fin.ext e, fun e => by rw [e];rfl⟩
  simp [value,cap,Fin.ext_iff] <;> omega

def mark : Word → Option (Bool × Bool)
  | a::b::c::_ => some (zero b c,decide (a≠2))
  | _ => none

def top (last : Bool) : Word := [2,0,if last then 1 else 0]

theorem top_eval (z : Bool) (l : Level) :
    eval (top z) l=raise l ∧ raise (raise l)=raise l ∧ raise (l+2)=raise l+2 := by
  decide +revert +kernel

private def final_table : Array Word := #[
  [0,0,2,1,0,0], [1,2,0,2,2,0], [0,1,0,2,2,0], [0,0,2,0,2,0],
  [0,0,1,2,2,0], [1,1,0,1,2,0], [0,2,0,0,2,0], [0,1,2,0,2,0],
  [0,1,0,0,2,0], [0,2,0,2,2,0], [1,1,0,2,2,0], [1,0,2,0,2,0],
  [0,0,2,0,0,0], [0,1,0,1,2,0], [0,0,1,0,2,0], [0,0,1,0,2,1]]

def final (g : Level → Bool) :=
  final_table[(g 0).toNat+2*(g 1).toNat+4*(g 2).toNat+8*(g 3).toNat]!

private def table (a b c d : Bool) (i : Level) : Bool := [a,b,c,d][i.val]!

theorem final_ok (g : Level → Bool) (v : Word) :
    (final g).length=6 ∧ mark (final g++v)=some (true,true) ∧
    ∀ i, eval (final g) i=pair false (g i) := by
  have b : ∀ a b c d : Bool, let f := table a b c d
      (final f).length=6 ∧ mark (final f++v)=some (true,true) ∧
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

theorem transfer (q : Q) {h : Nat} {l : Level} (a : legal h l) :
    legal (h-1) (send p q h l) ∧ (h≠0 → send p q h l=3) := by
  rcases a with rfl|rfl
  · exact ⟨Or.inl rfl,fun e => False.elim (e rfl)⟩
  unfold send
  split
  · exact ⟨Or.inl (by omega),fun e => False.elim (e (by assumption))⟩
  exact ⟨Or.inr rfl,fun _ => rfl⟩

theorem marked (q : Q) (x h : Nat) :
    mark (trace p q x h)=some (decide (x=0),decide (h=0)) := by
  cases x <;> cases h
  · have b := (final_ok (fun i => !p.accept q i) []).2.1
    rw [List.append_nil] at b
    exact b
  · rfl
  · rfl
  · rfl

theorem length (q : Q) (x h : Nat) :
    3*max x h+6≤(trace p q x h).length ∧ (trace p q x h).length≤11*x+3*h+6 := by
  induction x generalizing q h with
  | zero =>
    rw [trace]
    induction h with
    | zero => rw [finish,(final_ok _ []).1];decide
    | succ h ih =>
      rw [finish,List.length_append,show (top true).length=3 by rfl]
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

theorem observations {r : Row} {q : Q} {x h d : Nat} {l : Level}
    (a : Live r (trace p q x h) l d) (e : legal h l) :
    r (-1598)=decide (x=0) ∧ r (-1)=decide (h=0) ∧ run r 1 72=decide (value h l=0) := by
  have u {w : Word} (b : Holds r w (Line.clock d stripe) l)
      (g : mark w=some (decide (x=0),decide (h=0))) :
      r (-1598)=decide (x=0) ∧ r (-1)=decide (h=0) := by
    match w with
    | i::j::k::_ =>
      obtain ⟨c,f⟩ := flags b
      rw [mark,Option.some.injEq,Prod.mk.injEq] at g
      exact ⟨c.trans g.1,f.trans g.2⟩
    | [] | [_] | [_,_] => contradiction
  obtain ⟨c,g⟩ := u a.ready (marked p q x h)
  exact ⟨c,g,a.ready.read.2.2.trans (by simp [(cap_value e).2])⟩

end Rule30.Two.Feedback.Control.Boundary
