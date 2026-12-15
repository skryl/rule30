import Rule30.TwoRenewPipelineEffect

/-!
An arbitrary suffix with data bits 0 or 1 and independently chosen
zero or positive routing can preserve opposite live signs forever.
The actual computations at each date still depend on that job's data.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Word)
open Feedback.Five Feedback Recurrent

def later (f : Nat → Job) (i : Nat) (c : Bool) : Nat → Bool
  | 0 => c
  | n+1 => (f (i+n)).next (later f i c n)

def span (f : Nat → Job) (i n : Nat) :=
  (stream f).clock (i+n)-(stream f).clock i

variable {f : Nat → Job} {i : Nat} {x y : Row} {c : Bool}

theorem Ready.future (h : Ready f i x c) (n : Nat) :
    Ready f (i+n) (frame x (span f i n)) (later f i c n) := by
  induction n with
  | zero => simpa [span,later,frame_zero]
  | succ n ih =>
    have b : span f i (n+1)=span f i n+(f (i+n)).block.cost := by
      have r := (stream f).grows (Nat.le_add_right i n)
      rw [span,span,←Nat.add_assoc,Device.Stream.clock]
      change (stream f).clock (i+n)+(f (i+n)).block.cost-_=_
      omega
    rw [b,later,frame_add,←Nat.add_assoc]
    exact ih.next

def Job.keeps (j : Job) := j.arg.num≤1 ∧ (j.policy=3 ∨ j.policy=4)

theorem Job.small (j : Job) (c : Bool) (p : j.arg.num≤1) :
    j.answer c=(if c then 0 else j.arg.num+1) ∧ decide (j.answer c=0)=c := by
  unfold answer Binary.result
  cases c <;> simp <;> omega

theorem Job.polarity (j : Job) (c : Bool) (p : j.keeps) :
    j.next c=(c ^^ decide (j.policy=4)) := by
  rw [next,(j.small c p.1).2]
  rcases p.2 with e|e <;> rw [e] <;> cases c <;> cases decide (j.arg.num=0) <;> rfl

theorem opposite (p : ∀ a, i≤a → (f a).keeps) (c : Bool) (n : Nat) :
    later f i (!c) n=(!later f i c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := p (i+n) (by omega)
    rw [later,later,ih,Job.polarity _ _ e,Job.polarity _ _ e]
    cases (later f i c n) <;> cases decide ((f (i+n)).policy=4) <;> rfl

theorem Ready.outputs (h : Ready f i x c) (p : (f i).arg.num≤1) :
    let v := (f i).view x
    v.zero=c ∧ v.amount=(if c then 0 else (f i).arg.num+1) ∧
      v.residual=(if c then 0 else (f i).arg.num) := by
  have a := h.correct
  have b := (f i).small c p
  dsimp only
  rw [a.zero,a.residual,a.value,b.2,b.1]
  cases c <;> simp

theorem Ready.opposite (h : Ready f i x c) (g : Ready f i y (!c))
    (p : ∀ a, i≤a → (f a).keeps) (n : Nat) :
    let a := (f (i+n)).view (frame x (span f i n))
    let b := (f (i+n)).view (frame y (span f i n))
    b.zero=(!a.zero) ∧ a.amount≠b.amount ∧
      a.residual+b.residual=(f (i+n)).arg.num := by
  have u := (p (i+n) (by omega)).1
  obtain ⟨s,e,r⟩ := (h.future n).outputs u
  obtain ⟨t,w,v⟩ := (g.future n).outputs u
  dsimp only
  rw [s,t,e,r,w,v,Pipeline.opposite p]
  cases later f i c n <;> simp

theorem Ready.trigger {u v : Word} (h : Ready f i x true)
    (l : (f i).arg.low=true) (a : (f i).arg.high=u++false::v)
    (p : (f i).arg.num=1) (e : (f i).policy=3) :
    let old := (f i).view x
    let new := revisedView x u.length v.length
    old.amount=0 ∧ old.zero=true ∧ new.amount=2^(u.length+1) ∧
    new.residual=2^(u.length+1)-1 ∧ new.zero=false ∧
    Ready f (i+1) (frame old.post 2) true ∧ Ready f (i+1) (frame new.post 2) false := by
  have t := h.active
  have r := h.revised a
  have g := h.relay
  have z := (h.outputs (by omega)).1
  have w := (h.outputs (by omega)).2.1
  rw [Binary.Operand.num,l,a] at p
  rw [l,a] at t
  obtain ⟨b,m,n⟩ := t.debit_one p
  rw [e,h.data.standard,z] at g
  have d := r.2
  rw [e,r.1.standard,n] at d
  exact ⟨w,z,b,m,n,g,d⟩

end Rule30.Two.Renewal.Pipeline
