import Rule30.TwoFeedbackSwitchCode

/-!
The incoming positive-Y and label bits use an XOR encoding.
For a prescribed output parity, any Boolean function of both
bits may control the next label. The outgoing Y bit is then
determined by that parity and the next label.
-/
namespace Rule30.Two.Feedback.Control.Switch
open Recurrent (frame)

def legal (h : Nat) (l : Level) := h=0 ∨ positive l=true
def value (h : Nat) (l : Level) := h+(positive l).toNat
def level (y : Nat) (b : Bool) := bits (decide (y≠0)) b

theorem initial (y : Nat) (b : Bool) :
    legal (y-1) (level y b) ∧ value (y-1) (level y b)=y ∧ high (level y b)=b := by
  unfold legal level value
  rw [(reads _ _).1,(reads _ _).2]
  cases y <;> simp

theorem recover {h : Nat} {l : Level} (e : legal h l) :
    level (value h l) (high l)=l ∧ value h l-1=h ∧ (!positive l)=decide (value h l=0) := by
  have a : decide (value h l≠0)=positive l := by
    unfold value
    cases b : positive l with
    | false =>
      have z := e.resolve_right (by simp [b])
      simp [z]
    | true => simp
  rw [level,a,unpack,← a]
  have u : value h l-1=h := by
    rcases e with rfl|u
    · unfold value;cases positive l <;> rfl
    simp [value,u]
  exact ⟨rfl,u,by simp⟩

variable {Q : Type} (p : Schedule Q) (q : Q)

def select (b : Bool) (y : Nat) :=
  if y≤1 then p.transfer q (level y b) else level y b

def update (b : Bool) (y : Nat) :=
  if y≤1 then (positive (select p q b y)).toNat else y-1

def changePC (b : Bool) (y : Nat) := high (select p q b y)

def accepts (q : Q) (b : Bool) (y : Nat) : Nat → Bool
  | 0 => p.accept q (level y b)
  | x+1 => accepts (p.next q) (changePC p q b y) (update p q b y) x

theorem top_id {h : Nat} {l : Level} (a : legal h l) (b : h≠0) : raise l=l := by
  have v : ∀ l, positive l=true → raise l=l := by decide
  exact v l (a.resolve_left b)

theorem step_ok {h : Nat} {l : Level} (a : legal h l) :
    legal (h-1) (send p q h l) ∧
    changePC p q (high l) (value h l)=high (send p q h l) ∧
    update p q (high l) (value h l)=value (h-1) (send p q h l) := by
  unfold changePC update select
  rw [(recover a).1]
  by_cases u : h=0
  · have e : value h l≤1 := by unfold value;subst h;cases positive l <;> decide
    rw [if_pos e,if_pos e,send,if_pos u,u]
    exact ⟨Or.inl rfl,rfl,by simp [value]⟩
  have e : positive l=true := a.resolve_left u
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
    r (-1598)=decide (x=0) ∧ r 77=high l ∧ r 80=decide (value h l=0) ∧
      run r 11 69=(!high l) ∧ run r 37 57=decide (value h l=0) := by
  obtain ⟨b,c,v,u,g⟩ := head p q x h
  have k := a.ready
  rw [u] at k
  have s := (recover e).2.2
  exact ⟨(Boundary.flags k).1.trans g,(sensors k).1,(sensors k).2.trans s,
    sample k true,(sample k false).trans s⟩

theorem transfer {r : Row} {x h d : Nat} {l : Level}
    (a : Live r (trace p q (x+1) h) l d) (e : legal h l) :
    let s := frame r (42*(code p q h).length)
    s 77=changePC p q (high l) (value h l) ∧
    s 80=decide (update p q (high l) (value h l)=0) ∧
    Live s (trace p (p.next q) x (h-1)) (send p q h l) d := by
  have u := (transition p a).1
  obtain ⟨a,b,c⟩ := step_ok p q e
  rw [b,c]
  exact ⟨(sensors u.ready).1,(sensors u.ready).2.trans (recover a).2.2,u⟩

def decision (k : Bool) (f : Bool → Bool → Bool) :=
  classify k (fun l => f (high l) (positive l))

theorem choices (k : Bool) (f : Bool → Bool → Bool) (b y : Bool) :
    Allowed (decision k f) ∧ (compile (decision k f)).length=6 ∧
      eval (compile (decision k f)) (bits y b)=bits (k ^^ f b y) (f b y) := by
  unfold decision
  refine ⟨available _ _,(uniform _ _).1,?_⟩
  rw [(uniform _ _).2,classify,(reads _ _).2,(reads _ _).1]
  have z : ∀ u v, pair u v=bits (u ^^ v) v := by decide
  exact z _ _

theorem parity_limit (w : Word) (b c y z : Bool) (u : (y ^^ b)=(z ^^ c)) :
    let i := eval w (bits y b)
    let j := eval w (bits z c)
    (positive i ^^ high i)=(positive j ^^ high j) := by
  have r : ∀ i, (positive i ^^ high i)=low i := by decide
  simp only [r]
  exact parity w (bits y b) (bits z c) (by rw [bits,bits,(read_bits _ _).1,(read_bits _ _).1,u])

end Rule30.Two.Feedback.Control.Switch
