import Rule30.TwoFeedbackQuadGate

/-!
The four-state return handles unbounded X and Y. Its invariant is
Y=h+l with a unary h and a two-bit live l. While h>0 the low digit
is even. At h=0 the loop repeatedly refills Y to three on zero.
Both choices return the full packet and all remaining unary cells.
-/
namespace Rule30.Two.Feedback.Quad
open Recurrent Recurrent.Line Routing Routing.Op Packet

def head (q : Instruction) := if q.2 then cmd q.1 else op (q.1,false)

theorem safe_head (q : Instruction) : (head q).Safe := by
  unfold head
  split
  · exact cmd_safe _
  exact op_safe _

def control (q : Instruction) (y : Row) := (head q).load (Line.clock 41 y)

def load : Pad.Letters → Row → Row
  | [],y => y
  | q::qs,y => control q (load qs y)

def finish : Nat → Pad.Letters
  | 0 => [(true,false)]
  | h+1 => (false,false)::finish h

def letters : Nat → Nat → Pad.Letters
  | 0,h => finish h
  | x+1,h => (decide (h=0),true)::letters x (h-1)

theorem size (x h : Nat) : (letters x h).length=max x h+1 := by
  induction x generalizing h with
  | zero =>
    rw [letters]
    induction h with
    | zero => rfl
    | succ h ih => rw [finish,List.length_cons,ih];omega
  | succ x ih => rw [letters,List.length_cons,ih];omega

def allowed (h : Nat) (l : Level) := h=0 ∨ low l=false

def select (h : Nat) (l : Level) : Case :=
  if h=0 then ⟨2+l.val,by omega⟩ else ⟨l.val/2,by omega⟩

def amount (h : Nat) (l : Level) := h+l.val

def action (n : Nat) := if n=0 then 3 else n-1

def follow (y : Nat) : Nat → Nat
  | 0 => y
  | k+1 => follow (action y) k

def out (h : Nat) (l : Level) (e : Bool) := written (select h l) e

theorem balance (h : Nat) (l : Level) (v : allowed h l) :
    empty (select h l)=decide (h=0) ∧ level (select h l)=l ∧
    flag (select h l)=decide (amount h l=0) ∧
    amount (h-1) (out h l false)=action (amount h l) ∧
    (∀ e, allowed (h-1) (out h l e)) := by
  cases h with
  | zero => unfold allowed at *;decide +revert +kernel
  | succ h =>
    have f : ∀ j : Level, low j=false → j=0 ∨ j=2 := by decide +kernel
    have d := f l (v.resolve_left (by omega))
    rcases d with rfl|rfl <;>
      simp [empty,select,level,flag,amount,action,out,written,allowed,low,flipped] <;>
      intro e <;> cases e <;> decide

theorem swap (h : Nat) (l : Level) (e : Bool) :
    out h l (!e)=flipped (out h l e) ∧ out h (flipped l) e=flipped (out h l e) := by
  cases h with
  | zero => decide +revert +kernel
  | succ h =>
    have f : ∀ l, select (h+1) l=select 1 l := by intro j;simp [select]
    unfold out
    rw [f,f]
    decide +revert +kernel

structure Ready (r y : Row) (x h : Nat) (l : Level) : Prop where
  legal : At r (load (letters x h) y) (phase l)
  valid : allowed h l

variable {r y : Row} {x h : Nat} {l : Level}

theorem Ready.test (a : Ready r y x h l) :
    r (-11)=decide (x≠0) ∧ r (-1)=decide (h=0) ∧ r 42=low l ∧ (!r 78)=high l := by
  have f : ∀ l, (word (phase l)).testBit 42=low l ∧ (!(word (phase l)).testBit 78)=high l := by
    decide +kernel
  have d := f l
  rw [a.legal.data 42 (by decide),a.legal.data 78 (by decide)] at d
  obtain ⟨qs,e⟩ : ∃ qs, letters x h=(decide (h=0),decide (x≠0))::qs := by
    cases x with
    | zero => cases h <;> exact ⟨_,rfl⟩
    | succ x => rw [decide_eq_true (show x+1≠0 by omega)];exact ⟨_,rfl⟩
  have i := a.legal.base
  rw [e,load,control] at i
  let q := (decide (h=0),decide (x≠0))
  have g := (readied (safe_head q) i).1
  have b : ∀ q, (head q).width=19 ∧ (head q).bits.testBit 8=q.2 ∧
      (head q).bits.testBit 18=q.1 := by
    intro ⟨u,v⟩
    decide +revert +kernel
  rw [Present,(b q).1] at g
  exact ⟨(g 8 (by decide)).symm.trans (b q).2.1,(g 18 (by decide)).symm.trans (b q).2.2,d⟩

theorem Ready.initial (a : Ready r y (x+1) h l) :
    Initial r (load (letters x (h-1)) y) (select h l) := by
  have v := balance h l a.valid
  rw [Initial,v.1,v.2.1]
  exact a.legal

theorem Ready.feedback (a : Ready r y (x+1) h l) (e : Bool) :
    Ready (resume (branch r e)) y x (h-1) (out h l e) :=
  ⟨return_control a.initial e,(balance h l a.valid).2.2.2.2 e⟩

theorem Ready.next (a : Ready r y (x+1) h l) :
    Ready (frame r 42) y x (h-1) (out h l false) := by
  rw [← ordinary]
  exact a.feedback false

theorem Ready.decision (a : Ready r y (x+1) h l) (e : Bool) :
    run r 201 (-20)=decide (amount h l=0) ∧
    resume (branch r e) 42=branch r e (-23) ∧
    (!resume (branch r e) 78)=(branch r e (-13) ^^ branch r e (-20)) := by
  have p := (a.feedback e).test
  have g := wires a.initial e
  exact ⟨(taps a.initial).1.trans (balance h l a.valid).2.2.1,
    p.2.2.1.trans g.2,p.2.2.2.trans g.1⟩

theorem Ready.repeated (a : Ready r y x h l) (n : Nat) (u : n≤x) :
    ∃ b, Ready (frame r (42*n)) y (x-n) (h-n) b ∧ amount (h-n) b=follow (amount h l) n := by
  induction n generalizing r x h l with
  | zero => rw [Nat.mul_zero,frame_zero];exact ⟨l,a,rfl⟩
  | succ n ih =>
    cases x with
    | zero => omega
    | succ x =>
      obtain ⟨b,v,g⟩ := ih a.next (by omega)
      rw [show 42*(n+1)=42+42*n by omega,frame_add,Nat.succ_sub_succ,
        show h-(n+1)=h-1-n by omega,follow]
      rw [(balance h l a.valid).2.2.2.1] at g
      exact ⟨b,v,g⟩

theorem Ready.persistent (a : Ready r y (x+1) h l) (n : Nat) (u : n≤x) :
    ∃ b, Ready (frame (resume (branch r false)) (42*n)) y (x-n) (h-1-n) b ∧
      Ready (frame (resume (branch r true)) (42*n)) y (x-n) (h-1-n) (flipped b) := by
  have both {v w : Row} {j k : Nat} {b : Level} (f : Ready v y j k b)
      (g : Ready w y j k (flipped b)) (i : Nat) (e : i≤j) :
      ∃ b, Ready (frame v (42*i)) y (j-i) (k-i) b ∧
        Ready (frame w (42*i)) y (j-i) (k-i) (flipped b) := by
    induction i generalizing v w j k b with
    | zero => rw [Nat.mul_zero,frame_zero,frame_zero];exact ⟨b,f,g⟩
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        have z := g.next
        rw [(swap _ _ _).2] at z
        rw [show 42*(i+1)=42+42*i by omega,frame_add,frame_add w,Nat.succ_sub_succ,
          show k-(i+1)=k-1-i by omega]
        exact ih f.next z (by omega)
  apply both (a.feedback false) _ _ u
  rw [← (swap _ _ _).1]
  exact a.feedback true

end Rule30.Two.Feedback.Quad
