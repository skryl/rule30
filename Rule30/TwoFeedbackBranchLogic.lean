import Rule30.TwoFeedbackBranchGate

/-!
The live label bit is stored at physical site 77. Either value can
be supplied with the same X,Y and command tape. For Y at most one
a table computes a new label bit and low Y bit. Above one, Y falls
by one and the label bit is preserved. The schedule supplies the
table independently of the evolving label bit.
-/
namespace Rule30.Two.Feedback.Control.Branch
open Recurrent (frame)
open Wall (stripe)
open Boundary (trace code send result)

def legal (h : Nat) (l : Level) := h=0 ∨ low l=true
def value (h : Nat) (l : Level) := h+(low l).toNat
def level (y : Nat) (b : Bool) := pair (decide (y≠0)) b

theorem initial (y : Nat) (b : Bool) :
    legal (y-1) (level y b) ∧ value (y-1) (level y b)=y ∧ high (level y b)=b := by
  unfold legal level value
  rw [(read_bits _ _).1,(read_bits _ _).2]
  cases y <;> simp

theorem recover {h : Nat} {l : Level} (e : legal h l) :
    level (value h l) (high l)=l ∧ value h l-1=h ∧ (!low l)=decide (value h l=0) := by
  have a : decide (value h l≠0)=low l := by
    unfold value
    cases b : low l with
    | false =>
      have z := e.resolve_right (by simp [b])
      simp [z]
    | true => simp
  rw [level,a,pair_bits,← a]
  have u : value h l-1=h := by
    rcases e with rfl|u
    · unfold value;cases low l <;> rfl
    simp [value,u]
  exact ⟨rfl,u,by simp⟩

theorem reset {h : Nat} {l : Level} (u : legal h l) (b : Bool) :
    legal h (set l b) ∧ value h (set l b)=value h l ∧ high (set l b)=b := by
  unfold legal value set
  rw [(read_bits _ _).1,(read_bits _ _).2]
  exact ⟨u,rfl,rfl⟩

variable {Q : Type} (p : Schedule Q) (q : Q)

def select (b : Bool) (y : Nat) :=
  if y≤1 then p.transfer q (level y b) else level y b

def update (b : Bool) (y : Nat) :=
  if y≤1 then (low (select p q b y)).toNat else y-1

def changePC (b : Bool) (y : Nat) := high (select p q b y)

def accepts (q : Q) (b : Bool) (y : Nat) : Nat → Bool
  | 0 => p.accept q (level y b)
  | x+1 => accepts (p.next q) (changePC p q b y) (update p q b y) x

theorem top_id {h : Nat} {l : Level} (a : legal h l) (b : h≠0) : Boundary.raise l=l := by
  have v : ∀ l, low l=true → Boundary.raise l=l := by decide
  exact v l (a.resolve_left b)

theorem step_ok {h : Nat} {l : Level} (a : legal h l) :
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

theorem agrees {h : Nat} {l : Level} (a : legal h l) (x : Nat) :
    result p q h l x=accepts p q (high l) (value h l) x := by
  induction x generalizing q h l with
  | zero =>
    rw [result,accepts,(recover a).1]
    split
    · rfl
    rw [top_id a (by assumption)]
  | succ x ih =>
    obtain ⟨u,v,w⟩ := step_ok p q a
    rw [result,accepts,v,w,ih _ u]

theorem observations {r : Row} {x h d : Nat} {l : Level}
    (a : Live r (trace p q x h) l d) (e : legal h l) :
    r (-1598)=decide (x=0) ∧ r (-1)=decide (value h l≤1) ∧ r 77=high l ∧
      run r 1 56=decide (value h l=0) ∧ run r 2 70=decide (value h l=0) := by
  have u {w : Word} (b : Holds r w (Recurrent.Line.clock d stripe) l)
      (g : Boundary.mark w=some (decide (x=0),decide (h=0))) :
      r (-1598)=decide (x=0) ∧ r (-1)=decide (h=0) := by
    match w with
    | i::j::k::_ =>
      obtain ⟨c,f⟩ := Boundary.flags b
      rw [Boundary.mark,Option.some.injEq,Prod.mk.injEq] at g
      exact ⟨c.trans g.1,f.trans g.2⟩
    | [] | [_] | [_,_] => contradiction
  obtain ⟨c,g⟩ := u a.ready (Boundary.marked p q x h)
  obtain ⟨_,v,f⟩ := recover e
  exact ⟨c,g.trans (Bool.eq_iff_iff.mpr (by simp;omega)),a.ready.read.2.1,
    (read a.ready true).trans f,(read a.ready false).trans f⟩

theorem transfer {r : Row} {x h d : Nat} {l : Level}
    (a : Live r (trace p q (x+1) h) l d) (e : legal h l) :
    let s := frame r (42*(Boundary.code p q h).length)
    s 77=changePC p q (high l) (value h l) ∧
    value (h-1) (send p q h l)=update p q (high l) (value h l) ∧
    Live s (trace p (p.next q) x (h-1)) (send p q h l) d := by
  have u := (Boundary.transition p a).1
  obtain ⟨_,b,c⟩ := step_ok p q e
  exact ⟨u.ready.read.2.1.trans b.symm,c.symm,u⟩

end Rule30.Two.Feedback.Control.Branch
