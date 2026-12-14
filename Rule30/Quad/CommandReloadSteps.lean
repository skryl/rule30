import Rule30.Quad.CommandReload

/-!
Following an ordinary read, or one changed stored bit, all later
commands run on the actual row. A separate check shows the local
effect of either intervention and of restoring just the stored bit.
-/
namespace Rule30.Quad.Command.Stream
open Motion (Tape)
open Fresh (assign)

variable {l : Link} {x : Row} {v : Tape} {b d c : Bool} {a : Nat} {s : List Op}

theorem Link.forward (w : l.sound) (o : s.head?=some .imply)
    (h : Launch x (wire (l.script++s) v) a b)
    (z : l.Check a b b c) :
    l.Ordinary x b c ∧
    Launch (run x l.span) (wire s v) (advance a l.script) (!b || c) := by
  cases s with
  | nil => contradiction
  | cons j s =>
    have e : j=.imply := Option.some.inj o
    subst j
    rw [linked,wire] at h
    exact follow w h z

def Link.edit (l : Link) (x : Row) (d : Bool) :=
  assign (run x l.time) l.address (l.code d)

theorem Link.switch (w : l.sound) (o : s.head?=some .imply)
    (h : Launch x (wire (l.script++s) v) a b)
    (z : l.Check a b d c) :
    run x l.time l.address=l.code b ∧
    l.Readback (l.edit x d) d c ∧
    Launch (run (l.edit x d) l.rest) (wire s v)
      (advance (l.register a b d) l.get) (!d || c) := by
  cases s with
  | nil => contradiction
  | cons j s =>
    have e : j=.imply := Option.some.inj o
    subst j
    rw [linked,wire] at h
    obtain ⟨u,k⟩ := substitute w h z
    have r := u.2.1
    have f := u.2.2
    rw [l.real h.value] at r
    rw [written,l.real h.value] at k f
    exact ⟨r,f,k⟩

def Link.Effective (l : Link) (x : Row) :=
  let y := run x l.time
  let z := l.issued x true
  l.Ordinary x false false ∧
  Rightmost y z l.address ∧
  z l.address=l.code true ∧
  l.Readback z true false ∧
  l.Readback (assign y l.address (z l.address)) true false ∧
  l.Readback (assign z l.address (y l.address)) false false ∧
  ∀ b d, l.Delivered x b d false

theorem Link.effective (w : l.sound) (o : s.head?=some .imply)
    (h : Launch x (wire (l.script++s) v) a false)
    (z : ∀ b d, l.Check a b d false) :
    l.Effective x := by
  have plain := (forward w o h (z false false)).1
  have atLow := plain.2.2.1
  have low := l.real h.value
  have e : Rightmost (run x l.time) (l.issued x true) l.address := by
    rw [←low]
    exact l.separate x (by decide)
  have all : ∀ b d, l.Delivered x b d false := by
    cases s with
    | nil => contradiction
    | cons j s =>
      have a : j=.imply := Option.some.inj o
      subst j
      obtain ⟨⟨_,u⟩,word,_⟩ := h
      rw [linked,wire] at u
      exact fun b d => delivery w u word (z b d)
  have atHigh := (all true true).2.1
  have raw := (all true true).2.2
  rw [l.identical x atHigh] at raw
  have alone := (all false true).2.2
  rw [written,low] at alone
  refine ⟨plain,e,atHigh,raw,?_,?_,all⟩
  · rw [atHigh]
    exact alone
  · rw [atLow]
    exact (all true false).2.2

theorem Link.Effective.outcomes (w : l.Effective x) :
    let y := run x l.time
    let z := l.issued x true
    let next := fun u => run (run u l.rest) 8 1
    next y=true ∧ next z=false ∧
    next (assign y l.address (z l.address))=false ∧
    next (assign z l.address (y l.address))=true :=
  ⟨w.1.2.2.2.result,w.2.2.2.1.result,w.2.2.2.2.1.result,w.2.2.2.2.2.1.result⟩

end Rule30.Quad.Command.Stream
