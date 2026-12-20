import Rule30.BobbinLogicReturnWord

/-! A sequence of computed decisions rewrites the same binary word.
The two letter counts alone distinguish all finite histories when
started from a single copy of each letter. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Memory
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def events : Word → Nat → Nat
  | [],m => m
  | b::w,m => 5*events w m+b.toNat

def evolve (w : Word) : Word → Word
  | [] => w
  | b::s => evolve (rewrite b w) s

def steps (a : Banks) : Nat → Banks
  | 0 => a
  | k+1 => route transform (steps a k) (steps a k)

theorem block (a : Banks) (m k : Nat) (w s : Word) :
    turns (layout (steps a (s.length+k)) (text w) (events s m)) (50*s.length)=
      layout (steps a k) (text (evolve w s)) m := by
  induction s generalizing w with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons b s ih =>
    rw [List.length_cons,Nat.succ_add,steps,events,show 50*(s.length+1)=50+50*s.length by
      omega,turns.add,update,ite_self,ih,evolve]

theorem whole (a : Banks) (m : Nat) (w s : Word) :
    turns (layout (steps a s.length) (text w) (events s m)) (50*s.length)=
      layout a (text (evolve w s)) m := block a m 0 w s

def counts (w : Word) := (w.count false,w.count true)

def add (b : Bool) (p : Nat × Nat) :=
  if b then (p.2,p.1+p.2) else (p.1+p.2,p.1)

theorem changes (w : Word) (b : Bool) :
    counts (rewrite b w)=add b (counts w) := by
  induction w with
  | nil => cases b <;> rfl
  | cons x w ih =>
    rw [rewrite,List.flatMap_cons,←rewrite]
    cases b <;> cases x <;>
      simp [counts,add,morph,List.count_cons,Prod.mk.injEq] at ih ⊢ <;>
      constructor <;> omega

/-- Read the history with its most recent decision first. -/
def trace : Word → Nat × Nat
  | [] => (1,1)
  | b::s => add b (trace s)

theorem positive (s : Word) : 0<(trace s).1 ∧ 0<(trace s).2 := by
  induction s with
  | nil => exact ⟨by decide,by decide⟩
  | cons b s ih =>
    rw [trace,add]; split <;> constructor <;> dsimp only <;> omega

theorem order (b : Bool) (s : Word) :
    (trace (b::s)).1<(trace (b::s)).2 ↔ b=true := by
  have := positive s
  cases b <;> simp [trace,add] <;> omega

theorem separated (s : Word) (b : Bool) : (trace (b::s)).1≠(trace (b::s)).2 := by
  have := positive s
  cases b <;> simp [trace,add] <;> omega

theorem unique {u v : Word} (h : trace u=trace v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => exact False.elim (separated v b (by rw [←h];rfl))
  | cons b u ih =>
    cases v with
    | nil => exact False.elim (separated u b (by rw [h];rfl))
    | cons d v =>
      have e : b=d := by
        have k := order b u
        rw [h,order] at k
        cases b <;> cases d <;> simp_all
      subst d
      apply congrArg (List.cons b)
      apply ih
      rw [trace,trace,add,add] at h
      apply Prod.ext <;> cases b <;> simp only [Bool.false_eq_true,if_true,if_false,
        Prod.mk.injEq] at h <;> omega

theorem extend (w s t : Word) : evolve w (s++t)=evolve (evolve w s) t := by
  induction s generalizing w with
  | nil => rfl
  | cons b s ih => rw [List.cons_append,evolve,ih,evolve]

theorem readback (s : Word) : counts (evolve [false,true] s.reverse)=trace s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.reverse_cons,extend,evolve,evolve,changes,ih,trace]

theorem injective {s t : Word} (h : counts (evolve [false,true] s)=
    counts (evolve [false,true] t)) : s=t := by
  apply List.reverse_inj.mp
  apply unique
  rw [←readback,←readback t.reverse,List.reverse_reverse,List.reverse_reverse]
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Memory
