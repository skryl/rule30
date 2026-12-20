import Rule30.BobbinLogicReturnNormalLeading

/-! Insert multiple copies of a productive segment in arbitrary gaps
of an otherwise fixed controller. An equality of actions forces the
sum of the changes to be zero modulo five. The segments inserted in
different gaps need not enter on the same phases. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Leading
open Action (act shift rep)
open Stack (Same)
open Stack.Countdown (Quiet)
open Energy (mass)
set_option Elab.async false

/-- The first level at which a change is visible. -/
def First (u : Tape) (n : Nat) := Quiet u n ∧ ¬Zero n (shift u)

theorem find {u : Tape} (p : 0<mass u) : ∃n, First u n := by
  have step (n : Nat) (h : ¬Quiet u n) : ∃k, First u k := by
    induction n with
    | zero =>
      apply False.elim
      apply h
      intro s l
      rw [List.eq_nil_of_length_eq_zero l]
      rfl
    | succ n ih =>
      by_cases q : Quiet u n
      · refine ⟨n,q,?_⟩
        intro z
        apply h
        intro s l
        obtain ⟨t,i,rfl,m⟩ := Action.split l
        rw [Action.last,q _ m,z _ m,(show ∀i : Digit,i+0=i by decide)]
      exact ih q
  apply Classical.byContradiction
  intro g
  have e : Same u [] := by
    intro s
    rw [Action.none]
    apply Classical.byContradiction
    intro d
    exact g (step s.length (fun q => d (q s rfl)))
  exact Nat.ne_of_gt p e.vanishes

variable {u s : Tape} {n : Nat}

theorem power (q : Quiet u n) (l : s.length=n) (a : Nat) :
    act (rep u a) s=s ∧ shift (rep u a) s=phase a*shift u s := by
  induction a with
  | zero =>
    rw [rep,Action.none,(show ∀i : Digit,phase 0*i=0 by decide)]
    exact ⟨rfl,congrArg (fun v => (send 0 v).write) (Drift.Sends.empty s).2⟩
  | succ a ih =>
    rw [rep,Action.append,Action.shift.product,q s l,ih.1,ih.2,phase.add]
    exact ⟨rfl,(show ∀i j : Digit,j+i*j=(i+1)*j by decide) _ _⟩

structure Slot where
  left : Nat
  right : Nat
  stop : Tape

def read (b : Bool) (x : Slot) := if b then x.right else x.left

def compile (u : Tape) (b : Bool) : List Slot → Tape
  | [] => []
  | x::xs => rep u (read b x) ++ (x.stop ++ compile u b xs)

def terms (xs : List Slot) : Terms :=
  xs.map fun x => (phase x.left-phase x.right,x.stop)

private theorem sub (a b c d e f : Digit) :
    (a+b)-(c+d)=(a-c)+(b-d) ∧
    (a*e-c*e)=(a-c)*e ∧ (f+b)-(f+d)=b-d := by
  exact ⟨(show ∀a b c d : Digit,(a+b)-(c+d)=(a-c)+(b-d) by decide) _ _ _ _,
    (show ∀a c e : Digit,(a*e-c*e)=(a-c)*e by decide) _ _ _,
    (show ∀b d f : Digit,(f+b)-(f+d)=b-d by decide) _ _ _⟩

theorem signal (q : Quiet u n) (l : s.length=n) (xs : List Slot) :
    shift (compile u false xs) s - shift (compile u true xs) s =
      mix (terms xs) (shift u) s := by
  induction xs generalizing s with
  | nil =>
    rw [compile,compile]
    exact (show ∀i : Digit,i-i=0 by decide) _
  | cons x xs ih =>
    have a := power q l x.left
    have b := power q l x.right
    have d := ih (s:=act x.stop s) (by rw [Action.length,l])
    rw [compile,compile]
    simp only [read,Bool.false_eq_true,if_false,if_true,Action.shift.product,
      a.1,a.2,b.1,b.2,terms,List.map_cons,mix]
    have e := sub (phase x.left) (shift (compile u false xs) (act x.stop s))
      (phase x.right) (shift (compile u true xs) (act x.stop s))
      (shift u s) (shift x.stop s)
    rw [(sub _ _ _ _ 0 0).1,e.2.1,e.2.2,d]
    rfl

theorem measured (xs : List Slot) (t : First u n)
    (e : ∀s : Tape,s.length=n+1 → act (compile u false xs) s=act (compile u true xs) s) :
    total (terms xs)=0 := by
  apply Classical.byContradiction
  intro h
  apply t.2
  apply faithful h
  intro s l
  have g := congrArg List.getLast? (e (s++[0]) (by simp [l]))
  rw [Action.last,Action.last,List.getLast?_concat,List.getLast?_concat,
    (show ∀i : Digit,0+i=i by decide),(show ∀i : Digit,0+i=i by decide)] at g
  rw [←signal t.1 l,Option.some.inj g]
  exact (show ∀i : Digit,i-i=0 by decide) _

/-- No combination of insertions with nonzero total coefficient
can leave the phase action unchanged. -/
theorem required (xs : List Slot) (p : 0<mass u)
    (e : Same (compile u false xs) (compile u true xs)) : total (terms xs)=0 := by
  obtain ⟨_,t⟩ := find p
  exact measured xs t (fun s _ => e s)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal.Leading
