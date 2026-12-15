import Rule30.Plan.Pass

/-! A six-phase cyclic tag system. Every one writes another
one. The two longer appendants put a three-zero delay on
opposite sides of that one. -/
namespace Rule30.Quick.Islands.Ring.Tag

abbrev Tape := List Bool
def U : Tape := [false,false,false]
def V : Tape := [false,false,true,false,false,false]
def rules : Nat → Tape
  | 0 => V++U
  | 1 => U++V
  | _ => V

def machine : CTS.Program where
  size := 6
  positive := by decide
  rules p := rules p.val

def target : Rule30.Plan.Target where
  prog := machine
  mark := ⟨5,by decide⟩
  width := 9
  expands := by decide
  fits := by decide +kernel

abbrev Cfg := CTS.Config machine

def cfg (p : Nat) (w : Tape) : Cfg := ⟨⟨p%6,Nat.mod_lt _ (by decide)⟩,w⟩

def go (x : Cfg) (n : Nat) := iterateSource CTS.next x n
def fine (x : Cfg) := ¬CTS.halted x ∧ ¬target.marked x

theorem add (x : Cfg) (a b : Nat) : go x (a+b)=go (go x a) b := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add];exact ih (CTS.next x)

theorem same {p q : Nat} (h : p%6=q%6) (w : Tape) : cfg p w=cfg q w := by
  unfold cfg
  congr 1
  exact Fin.ext h

def generated (p : Nat) : Tape → Tape
  | [] => []
  | b::w => (if b then rules (p%6) else []) ++ generated (p+1) w

theorem single (p : Nat) (b : Bool) (w : Tape) :
    CTS.next (cfg p (b::w))=cfg (p+1) (w++if b then rules (p%6) else []) := by
  have a : cfg (p%6+1) (w++if b then rules (p%6) else [])=
      cfg (p+1) (w++if b then rules (p%6) else []) := same (by omega) _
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
    ¬CTS.halted s ∧ s.phase.val=(p+j)%6 ∧ s.tape.head?=w[j]? := by
  induction w generalizing p j y with
  | nil => simp at l
  | cons b w ih =>
    cases j with
    | zero => exact ⟨by intro h;contradiction,rfl,rfl⟩
    | succ j =>
      rw [List.cons_append,next]
      simp only [single,List.append_assoc,List.getElem?_cons_succ]
      have q := ih (p+1) (y++if b then rules (p%6) else []) j (by simpa using l)
      rw [show p+1+j=p+(j+1) by omega] at q
      exact q

theorem check (p : Nat) (w y : Tape) (j : Nat) (l : j<w.length) :
    target.marked (go (cfg p (w++y)) j) ↔ (p+j)%6=5 ∧ w[j]?=some true := by
  have h := during p w y j l
  rw [Rule30.Plan.Target.marked,Fin.ext_iff,h.2.1,h.2.2]
  rfl

def source (w : Tape) (j : Nat) := go (CTS.initial machine w) j

def payload (w : Tape) := generated 0 w

def final (w : Tape) := w.length+(payload w).length

theorem more (w : Tape) (j : Nat) : source w (j+1)=CTS.next (source w j) :=
  add _ j 1

theorem write_all (w : Tape) : source w w.length=cfg w.length (payload w) := by
  have a := drain 0 w []
  rw [List.append_nil,Nat.zero_add,List.nil_append] at a
  exact a

theorem first (w : Tape) (j : Nat) (l : j<w.length) :
    target.marked (source w j) ↔ j%6=5 ∧ w[j]?=some true := by
  have a := check 0 w [] j l
  rw [List.append_nil,Nat.zero_add] at a
  exact a

theorem second (w : Tape) (r : Nat) (l : r<(payload w).length) :
    target.marked (source w (w.length+r)) ↔ (w.length+r)%6=5 ∧ (payload w)[r]?=some true := by
  rw [source,add]
  change target.marked (go (source w w.length) r) ↔ _
  rw [write_all]
  have a := check w.length (payload w) [] r l
  rwa [List.append_nil] at a

theorem consume (w : Tape) :
    source w (final w)=cfg (final w) (generated w.length (payload w)) := by
  rw [final,source,add]
  change go (source w w.length) _=_
  rw [write_all]
  have a := drain w.length (payload w) []
  rwa [List.append_nil,List.nil_append] at a

end Rule30.Quick.Islands.Ring.Tag
