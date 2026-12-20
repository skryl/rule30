import Rule30.BobbinLogicReturnCountdown

/-! One repeated word on a phase channel. Wherever it first changes
a history, the changed coordinate translates by a fixed nonzero
amount modulo five. The first five histories are therefore distinct. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
open Action (act rep)
set_option Elab.async false

def stable (P : Tape → Prop) (u : Tape) := ∀s,P s → P (act u s)
def five (P : Tape → Prop) :=
  ∃f : Digit → Tape,(∀i,P (f i)) ∧ ∀i j,f i=f j → i=j
def grid (P : Tape → Prop) :=
  ∃f : Digit → Digit → Tape,(∀i j,P (f i j)) ∧ ∀i j k l,f i j=f k l → i=k ∧ j=l

variable {P : Tape → Prop} {u v s : Tape} {p : Digit}

theorem stable.join (a : stable P u) (b : stable P v) : stable P (u++v) := by
  intro s h
  rw [Action.append]
  exact b _ (a _ h)

theorem stable.many (a : stable P u) (n : Nat) : stable P (rep u n) := by
  induction n with
  | zero => intro s e;rw [rep,Action.none];exact e
  | succ n ih => exact a.join ih

def shift (u : Tape) := (send 0 u).write

theorem head (u : Tape) (p : Digit) (s : Tape) :
    act u (p::s)=(p+shift u)::act (send p u).ones s := by
  rw [act,Action.translate]
  rfl

def advance (p d : Digit) : Nat → Digit
  | 0 => p
  | n+1 => advance p d n+d

theorem distinct (p d : Digit) (e : p+d≠p) (i j : Digit)
    (h : advance p d i.val=advance p d j.val) : i=j := by
  decide +revert +kernel

theorem first (u : Tape) (p : Digit) (s : Tape) (n : Nat) :
    ∃w,act (rep u n) (p::s)=advance p (shift u) n::w := by
  induction n with
  | zero => rw [rep,Action.none];exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨w,h⟩ := ih
    rw [Action.rep.back,Action.append,h,head,advance]
    exact ⟨_,rfl⟩

theorem fixed (e : p+shift u=p) (s : Tape) (n : Nat) :
    act (rep u n) (p::s)=p::act (rep (send p u).ones n) s := by
  induction n with
  | zero => rw [rep,rep,Action.none,Action.none]
  | succ n ih =>
    rw [Action.rep.back,Action.append,ih,head,e,Action.rep.back (send p u).ones,Action.append]

theorem orbit (h : act u s≠s) (i j : Digit)
    (e : act (rep u i.val) s=act (rep u j.val) s) : i=j := by
  induction s generalizing u with
  | nil => exact False.elim (h rfl)
  | cons p s ih =>
    by_cases d : p+shift u=p
    · rw [fixed d,fixed d] at e
      apply ih (u:=(send p u).ones) _ (List.cons.inj e).2
      exact fun z => h (by rw [head,d,z])
    obtain ⟨_,a⟩ := first u p s i.val
    obtain ⟨_,b⟩ := first u p s j.val
    rw [a,b] at e
    exact distinct p _ d i j (List.cons.inj e).1

theorem move (a : stable P u) (b : P s) (h : act u s≠s) : five P :=
  ⟨fun i => act (rep u i.val) s,fun i => a.many i.val _ b,orbit h⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
