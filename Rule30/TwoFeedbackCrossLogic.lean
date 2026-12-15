import Rule30.TwoFeedbackCrossStation

/-!
The parity-changing commands act on the original two-counter
label bit and Y bit. A bottom transfer can now route arbitrary
Boolean choices to arbitrary pairs of target configurations.
-/
namespace Rule30.Two.Feedback.Control.Cross
open Wall (detector)
open Recurrent (frame)
open Branch (legal value level recover initial)

structure Course (Q : Type) where
  next : Q → Q
  transfer : Q → Level → Level
  accept : Q → Level → Bool

variable {Q : Type} (p : Course Q)

private def exits : Schedule Q :=
  ⟨p.next,fun _ l => l,fun _ => (by decide : Control.Allowed (fun l => l)),p.accept⟩

def code (q : Q) (h : Nat) : Program :=
  if h=0 then embed [0,0,0,0]++compile (p.transfer q) else embed (Boundary.top false)

def send (q : Q) (h : Nat) (l : Level) := if h=0 then p.transfer q l else Boundary.raise l

def trace (q : Q) : Nat → Nat → Program
  | 0,h => embed (Boundary.finish (exits p) q h)
  | x+1,h => code p q h++trace (p.next q) x (h-1)

theorem code_ok (q : Q) (h : Nat) (l : Level) :
    3≤cost (code p q h) ∧ cost (code p q h)≤16 ∧
      eval (code p q h) l=send p q h l := by
  unfold code send
  split
  · have u : ∀ l, Control.eval [0,0,0,0] l=l := by decide
    obtain ⟨a,g⟩ := compiler (p.transfer q)
    rw [add,embed_cost,a,compose,embed_eval,g,u]
    exact ⟨by decide,by decide,rfl⟩
  rw [embed_cost,embed_eval]
  exact ⟨by decide,by decide,(Boundary.top_eval _ _).1⟩

theorem length (q : Q) (x h : Nat) :
    3*max x h+6≤cost (trace p q x h) ∧ cost (trace p q x h)≤16*x+3*h+6 := by
  induction x generalizing q h with
  | zero =>
    rw [trace,embed_cost]
    exact Boundary.length (exits p) q 0 h
  | succ x ih =>
    obtain ⟨u,v,_⟩ := code_ok p q h 0
    have a := ih (p.next q) (h-1)
    rw [trace,add]
    omega

theorem front (q : Q) (x h : Nat) :
    ∃ a b c : Letter, ∃ v, trace p q x h=letter a::letter b::letter c::v ∧
      Boundary.zero b c=decide (x=0) ∧ decide (a≠2)=decide (h=0) := by
  cases x with
  | zero =>
    have g := Boundary.marked (exits p) q 0 h
    rw [Boundary.trace] at g
    rw [trace]
    generalize Boundary.finish (exits p) q h=w at g ⊢
    match w with
    | a::b::c::v =>
      rw [Boundary.mark,Option.some.injEq,Prod.mk.injEq] at g
      exact ⟨a,b,c,embed v,rfl,g⟩
    | [] | [_] | [_,_] => contradiction
  | succ x =>
    cases h with
    | zero =>
      refine ⟨0,0,0,_,rfl,rfl,rfl⟩
    | succ h =>
      refine ⟨2,0,0,_,rfl,rfl,rfl⟩

theorem readings {r : Row} {q : Q} {x h d : Nat} {l : Level}
    (a : Ready r (trace p q x h) l d) (e : legal h l) :
    r (-1598)=decide (x=0) ∧ r (-1)=decide (value h l≤1) ∧ r 77=high l ∧
      run r 1 56=decide (value h l=0) ∧ run r 2 70=decide (value h l=0) := by
  obtain ⟨i,j,k,v,g,c,f⟩ := front p q x h
  have u := a.ready
  rw [g] at u
  have b : Holds r [i,j,k] (load v (Recurrent.Line.clock d Wall.stripe)) l := by
    unfold Live at u
    rw [load,load,load,load_letter,load_letter,load_letter] at u
    exact u
  obtain ⟨s,z⟩ := Boundary.flags b
  obtain ⟨_,w,t⟩ := recover e
  exact ⟨s.trans c,(z.trans f).trans (Bool.eq_iff_iff.mpr (by simp;omega)),b.read.2.1,
    (Branch.read b true).trans t,(Branch.read b false).trans t⟩

theorem transition {r : Row} {q : Q} {x h d : Nat} {l : Level}
    (a : Ready r (trace p q (x+1) h) l d) :
    Ready (frame r (42*cost (code p q h))) (trace p (p.next q) x (h-1)) (send p q h l) d ∧
    run (board r (trace p q (x+1) h) d) (546*cost (code p q h))=
      board (frame r (42*cost (code p q h))) (trace p (p.next q) x (h-1)) d := by
  rw [trace] at a ⊢
  have u := a.visit
  rw [(code_ok _ _ _ _).2.2] at u
  exact u

def select (q : Q) (b : Bool) (y : Nat) :=
  if y≤1 then p.transfer q (level y b) else level y b

def update (q : Q) (b : Bool) (y : Nat) :=
  if y≤1 then (low (select p q b y)).toNat else y-1

def changePC (q : Q) (b : Bool) (y : Nat) := high (select p q b y)

def accepts (q : Q) (b : Bool) (y : Nat) : Nat → Bool
  | 0 => p.accept q (level y b)
  | x+1 => accepts (p.next q) (changePC p q b y) (update p q b y) x

theorem top_id {h : Nat} {l : Level} (a : legal h l) (b : h≠0) : Boundary.raise l=l := by
  have v : ∀ l, low l=true → Boundary.raise l=l := by decide
  exact v l (a.resolve_left b)

theorem step_ok (q : Q) {h : Nat} {l : Level} (a : legal h l) :
    legal (h-1) (send p q h l) ∧
    changePC p q (high l) (value h l)=high (send p q h l) ∧
    update p q (high l) (value h l)=value (h-1) (send p q h l) := by
  unfold changePC update select
  rw [(recover a).1]
  by_cases u : h=0
  · have e : value h l≤1 := by unfold value;subst h;cases low l <;> decide
    rw [if_pos e,if_pos e,send,if_pos u,u]
    exact ⟨Or.inl rfl,rfl,by simp [value]⟩
  have e : low l=true := a.resolve_left u
  have f : ¬value h l≤1 := by simp [value,e];omega
  rw [if_neg f,if_neg f,send,if_neg u,top_id a u]
  exact ⟨Or.inr e,rfl,by simp [value,e];omega⟩


theorem output (q : Q) (x : Nat) {h : Nat} {l : Level} (a : legal h l) :
    eval (trace p q x h) l=pair false (!accepts p q (high l) (value h l) x) := by
  induction x generalizing q h l with
  | zero =>
    have g := Boundary.output (exits p) q 0 h l
    rw [Boundary.trace,Branch.agrees _ _ a,Branch.accepts] at g
    rw [trace,embed_eval,accepts]
    exact g
  | succ x ih =>
    obtain ⟨u,v,w⟩ := step_ok p q a
    rw [trace,compose,(code_ok _ _ _ _).2.2,ih _ u,accepts,v,w]

theorem alarm {r : Row} {q : Q} {x h d : Nat} {l : Level}
    (a : Ready r (trace p q x h) l d) (b : legal h l) (t : Nat) :
    detector.fires (run (board r (trace p q x h) d) t) ↔
      t=13*distance (trace p q x h) d+4 ∧ accepts p q (high l) (value h l) x=true := by
  have u : low (eval (trace p q x h) l)=false := by rw [output _ _ _ b,(read_bits _ _).1]
  have e : ∀ b : Bool, pair false (!b)=0 ↔ b=true := by decide
  rw [a.alarm u,output _ _ _ b,e]

theorem quiet {r : Row} {q : Q} {x h d t : Nat} {l : Level}
    (a : Ready r (trace p q x h) l d) (e : t≤546*cost (trace p q x h)) :
    ¬detector.fires (run (board r (trace p q x h) d) t) :=
  (a.space.guarded (by have := length p q x h;omega)).silent a.ready.base (by omega)

end Rule30.Two.Feedback.Control.Cross
