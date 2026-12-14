import Rule30.Quad.CommandArchive

/-!
The same test is used for ordinary rows, a single raw substitution,
a single archive substitution, and restoration after an earlier edit.
The comparison checks both input sites of the receiving gate.
-/
namespace Rule30.Quad.Command.Stream
open Motion (Tape)
open Fresh (assign)
open Compact (Suffix)

def Link.Check (l : Link) (a : Nat) (b d c : Bool) :=
  (l.record a b).testBit l.index=l.code b ∧
  (advance (l.register a b d) l.delay).testBit 6=d ∧
  (advance (l.register a b d) l.get).testBit 6=c

instance (l : Link) (a : Nat) (b d c : Bool) : Decidable (l.Check a b d c) := by
  unfold Link.Check
  infer_instance

def Link.Readback (l : Link) (x : Row) (d c : Bool) :=
  let y := run x l.wait
  let z := run x l.rest
  x 6=false ∧ y 6=false ∧ y 7=d ∧ run y 8 1=d ∧
  z 6=(!d) ∧ z 7=c ∧ run z 8 1=(!d || c) ∧
  (∀ a, run (assign z 7 a) 8 1=(!d || a)) ∧
  ∀ b, let u := run (assign (run y 8) 1 b) (interval l.line)
       u 6=(!b) ∧ ∀ a, run (assign u 7 a) 8 1=(!b || a)

def Link.Delivered (l : Link) (x : Row) (b d c : Bool) :=
  run (assign (run x 8) 1 b) 272 1=true ∧
  l.issued x b l.address=l.code b ∧
  l.Readback (l.written x b d) d c

def Link.Ordinary (l : Link) (x : Row) (b c : Bool) :=
  run x 8 1=b ∧ run x 280 1=true ∧
  run x l.time l.address=l.code b ∧
  l.Readback (run x l.time) b c

structure Launch (x : Row) (v : Tape) (a : Nat) (b : Bool) : Prop where
  ready : ∃ p, Input x v p
  word : Suffix x 1 a
  value : run x 8 1=b

variable {l : Link} {x : Row} {v : Tape} {p b d c : Bool} {a : Nat}

theorem Link.readback (w : l.sound) (h : Input x (wire l.get (controller .imply v)) true)
    (s : Suffix x 1 a) (m : (advance a l.delay).testBit 6=d)
    (r : (advance a l.get).testBit 6=c) :
    l.Readback x d c := by
  have t : run x l.rest 7=c := ((packed h s) 6).symm.trans r
  have f : x 6=false := h.data
  rw [get,linked,wire] at h
  have u := held w.1 h
  have e : run x l.wait 7=d := ((packed h s) 6).symm.trans m
  have g : run (run x l.wait) 8 1=d := u.run8.2.trans e
  have k : Read (run (run x l.wait) 8) (wire l.line (controller .imply v)) := u.run8.1
  have q := held w.2 k.next
  rw [g,←run_add,←run_add,←run_add,
    show l.wait+(8+(264+l.line.length*272))=l.rest by
      rw [l.times.2.2,interval];omega] at q
  have j := q.run8.2
  rw [t] at j
  exact ⟨f,u.data,e,g,q.data,t,j,fun b => (q.set b).1,reused w.2 k⟩

theorem Link.delivery (w : l.sound)
    (h : Input x (wire l.script (controller .imply v)) p)
    (s : Suffix x 1 a) (z : l.Check a b d c) :
    l.Delivered x b d c := by
  rw [script,linked] at h
  have j := l.recorded h s b
  have t : l.issued x b l.address=l.code b := (j.2.2 _).symm.trans z.1
  have u := l.changed h s b d
  exact ⟨j.1,t,readback w u.1 u.2 z.2.1 z.2.2⟩

theorem Link.ordinary (z : l.Delivered x b b c) (e : run x 8 1=b) :
    l.Ordinary x b c := by
  have k := l.identical x z.2.1
  rw [l.real e] at k
  have a := z.1
  have r := z.2.1
  have m := z.2.2
  have f : assign (run x 8) 1 b=run x 8 := by
    funext j
    rw [assign]
    split
    · subst j;exact e.symm
    rfl
  rw [f,←run_add] at a
  rw [l.real e] at r
  rw [k] at m
  exact ⟨e,a,r,m⟩

theorem Link.Readback.result (z : l.Readback x d c) :
    run (run x l.rest) 8 1=(!d || c) := z.2.2.2.2.2.2.1

theorem Link.Ordinary.result (z : l.Ordinary x b c) :
    run (run x l.span) 8 1=(!b || c) := by
  rw [l.times.2.1,run_add]
  exact z.2.2.2.result

theorem Link.follow (w : l.sound)
    (h : Launch x (wire l.script (controller .imply v)) a b)
    (z : l.Check a b b c) :
    l.Ordinary x b c ∧
    Launch (run x l.span) (controller .imply v) (advance a l.script) (!b || c) := by
  obtain ⟨⟨p,t⟩,s,e⟩ := h
  have k := ordinary (delivery w t s z) e
  exact ⟨k,passage t,packed t s,k.result⟩

theorem Link.substitute (w : l.sound)
    (h : Launch x (wire l.script (controller .imply v)) a b)
    (z : l.Check a b d c) :
    l.Delivered x b d c ∧
    Launch (run (l.written x b d) l.rest) (controller .imply v)
      (advance (l.register a b d) l.get) (!d || c) := by
  obtain ⟨⟨p,t⟩,s,_⟩ := h
  have k := delivery w t s z
  rw [script,linked] at t
  have u := l.changed t s b d
  exact ⟨k,passage u.1,packed u.1 u.2,k.2.2.result⟩

end Rule30.Quad.Command.Stream
