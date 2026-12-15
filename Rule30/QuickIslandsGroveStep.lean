import Rule30.Plan.Pass

/-! A ten-phase program. A packet can be copied or interpreted
according to the evolving source phase. -/
namespace Rule30.Quick.Islands.Grove
abbrev Tape := List Bool
inductive Letter where
  | idle
  | toggle
  | test
  deriving DecidableEq, Repr

abbrev Data := List Letter
def H : Tape := [true,false,false,false,false]
def U : Tape := [false,false,false,false,false]
def V : Tape := [false,false,false,false,false,false,false,false,false,true]

def flag : Letter → Tape
  | .toggle => [false,true,false,false,false,false,false,false,false,false]
  | .test => [false,false,true,false,false,false,false,false,false,false]
  | .idle => [false,false,false,true,false,false,false,false,false,false]

def out : Letter → Tape
  | .idle => []
  | .toggle => U
  | .test => V

def rules : Nat → Tape
  | 0 => H++H++H
  | 1 => flag .toggle
  | 2 => flag .test
  | 3 => flag .idle
  | 6 => U
  | 7 => V
  | _ => []

def machine : CTS.Program where
  size := 10
  positive := by decide
  rules p := rules p.val

def target : Rule30.Plan.Target where
  prog := machine
  mark := ⟨9,by decide⟩
  width := 15
  expands := by decide
  fits := by decide +kernel

abbrev Cfg := CTS.Config machine

def cfg (p : Nat) (w : Tape) : Cfg := ⟨⟨p%10,Nat.mod_lt _ (by decide)⟩,w⟩

def go (x : Cfg) (n : Nat) := iterateSource CTS.next x n
def fine (x : Cfg) := ¬CTS.halted x ∧ ¬target.marked x

theorem add (x : Cfg) (a b : Nat) : go x (a+b)=go (go x a) b := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add];exact ih (CTS.next x)

theorem same {p q : Nat} (h : p%10=q%10) (w : Tape) : cfg p w=cfg q w := by
  unfold cfg
  congr 1
  exact Fin.ext h

def generated (p : Nat) : Tape → Tape
  | [] => []
  | b::w => (if b then rules (p%10) else []) ++ generated (p+1) w

theorem single (p : Nat) (b : Bool) (w : Tape) :
    CTS.next (cfg p (b::w))=cfg (p+1) (w++if b then rules (p%10) else []) := by
  have a : cfg (p%10+1) (w++if b then rules (p%10) else [])=
      cfg (p+1) (w++if b then rules (p%10) else []) := same (by omega) _
  rw [←a]
  cases b
  · simp only [Bool.false_eq_true,if_false,List.append_nil];rfl
  rfl

theorem next (x : Cfg) (j : Nat) : go x (j+1)=go (CTS.next x) j := rfl

theorem drain (p : Nat) (w y : Tape) :
    go (cfg p (w++y)) w.length=cfg (p+w.length) (y++generated p w) := by
  induction w generalizing p y with
  | nil => simp [generated,go,iterateSource]
  | cons b w ih =>
    rw [List.length_cons,List.cons_append,next]
    rw [single,List.append_assoc,ih,generated,List.append_assoc,
      show p+1+w.length=p+(w.length+1) by omega]

theorem during (p : Nat) (w y : Tape) (j : Nat) (l : j<w.length) :
    let s := go (cfg p (w++y)) j
    ¬CTS.halted s ∧ s.phase.val=(p+j)%10 ∧ s.tape.head?=w[j]? := by
  induction w generalizing p j y with
  | nil => simp at l
  | cons b w ih =>
    cases j with
    | zero => exact ⟨by intro h;contradiction,rfl,rfl⟩
    | succ j =>
      rw [List.cons_append,next]
      simp only [single,List.append_assoc,List.getElem?_cons_succ]
      have q := ih (p+1) (y++if b then rules (p%10) else []) j (by simpa using l)
      rw [show p+1+j=p+(j+1) by omega] at q
      exact q

theorem check (p : Nat) (w y : Tape) (j : Nat) (l : j<w.length) :
    target.marked (go (cfg p (w++y)) j) ↔ (p+j)%10=9 ∧ w[j]?=some true := by
  have h := during p w y j l
  rw [Rule30.Plan.Target.marked,Fin.ext_iff,h.2.1,h.2.2]
  rfl

structure Safe (x : Cfg) (n : Nat) (z : Cfg) : Prop where
  exact : go x n=z
  quiet : ∀ j<n,fine (go x j)

theorem Safe.refl (x : Cfg) : Safe x 0 x := ⟨rfl,by intro j h;omega⟩

theorem Safe.trans {x y z : Cfg} {n m : Nat} (a : Safe x n y) (b : Safe y m z) :
    Safe x (n+m) z := by
  refine ⟨by rw [add,a.exact,b.exact],?_⟩
  intro j l
  by_cases q : j<n
  · exact a.quiet _ q
  rw [show j=n+(j-n) by omega,add,a.exact]
  exact b.quiet _ (by omega)

theorem read (p : Nat) (w y : Tape)
    (h : ∀ j : Fin w.length,(p+j.val)%10=9 → w[j.val]?≠some true) :
    Safe (cfg p (w++y)) w.length (cfg (p+w.length) (y++generated p w)) := by
  refine ⟨drain _ _ _,?_⟩
  intro j l
  refine ⟨(during _ _ _ _ l).1,?_⟩
  rw [check _ _ _ _ l]
  exact fun u => h ⟨j,l⟩ u.1 u.2

end Rule30.Quick.Islands.Grove
