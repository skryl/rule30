import Rule30.Quad.CommandStreamCarry

/-!
Between two physical implications a computed answer is stored
beyond the original input, after resetting the flag. The delayed
read at site 7 is then given to another implication.
-/
namespace Rule30.Quad.Command.Stream
open Motion (Tape)
open Fresh (assign)
open Compact (Suffix)
open Remote (fill)

structure Link where
  pause : Nat
  delay : List Op
  line : List Op
  invert : Bool

def Link.put (l : Link) := Op.imply::Op.set::List.replicate l.pause Op.keep
def Link.get (l : Link) := l.delay++Op.imply::l.line
def Link.script (l : Link) := l.put++l.get
def Link.time (l : Link) := (l.pause+2)*272
def Link.index (l : Link) := 536+l.pause*272
def Link.address (l : Link) := (1:Int)+↑l.index
def Link.wait (l : Link) := l.delay.length*272
def Link.rest (l : Link) := l.get.length*272
def Link.span (l : Link) := l.script.length*272
def Link.sound (l : Link) := Carries l.delay ∧ Carries l.line
def Link.code (l : Link) (b : Bool) := b ^^ l.invert

instance (l : Link) : Decidable l.sound := by unfold Link.sound;infer_instance

theorem Link.times (l : Link) :
    l.time=8+l.index ∧ l.span=l.time+l.rest ∧ l.rest=l.wait+8+interval l.line := by
  unfold span script time index rest wait interval put get
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

def Link.issued (l : Link) (x : Row) (b : Bool) :=
  run (assign (run x 8) 1 b) l.index

def Link.written (l : Link) (x : Row) (b d : Bool) :=
  assign (l.issued x b) l.address (l.code d)

def Link.record (l : Link) (a : Nat) (b : Bool) :=
  advance (returned (fill (sampleWord .imply a) 0 b))
    (Op.set::List.replicate l.pause Op.keep)

def Link.register (l : Link) (a : Nat) (b d : Bool) :=
  fill (l.record a b) l.index (l.code d)

variable {l : Link} {x : Row} {v : Tape} {p b d : Bool} {a : Nat}

theorem Link.recorded (l : Link) (h : Input x (wire l.put v) p)
    (s : Suffix x 1 a) (b : Bool) :
    let y := l.issued x b
    run (assign (run x 8) 1 b) 272 1=true ∧
    Input y v true ∧ Suffix y 1 (l.record a b) := by
  rw [put,wire,wire] at h
  have m : Read (run x 8) (controller .set (wire _ v)) := h.run8.1
  have k := m.sent b
  have t := (m.replace b).word (Remote.suffix (h.packed s) 0 b)
  have w := straight l.pause
  have u := held w (show Input _ _ true from k.round)
  have z := packed (show Input _ _ true from k.round) (k.fast t)
  have g := k.run8.2
  rw [←run_add] at g
  rw [←run_add,←run_add,List.length_replicate] at u z
  rw [show 264+(272+l.pause*272)=l.index by unfold index;omega] at u z
  rw [record,step]
  exact ⟨g,u,z⟩

theorem Link.separate (l : Link) (x : Row) (e : b≠d) :
    Rightmost (l.issued x b) (l.issued x d) l.address := by
  have r : Rightmost (assign (run x 8) 1 b) (assign (run x 8) 1 d) 1 := by
    constructor
    · simpa [assign] using e
    intro i hi
    rw [assign,assign,if_neg (by omega),if_neg (by omega)]
  exact r.after l.index

theorem Link.changed (l : Link) (h : Input x (wire l.put v) p)
    (s : Suffix x 1 a) (b d : Bool) :
    let y := l.written x b d
    Input y v true ∧ Suffix y 1 (l.register a b d) := by
  have u := l.recorded h s b
  exact ⟨Recall.keep u.2.1 (j:=l.address) (by unfold address index;omega) _,
    Remote.suffix u.2.2 _ _⟩

theorem Link.identical (l : Link) (x : Row) (z : l.issued x b l.address=l.code b) :
    l.written x b b=l.issued x b := by
  funext j
  rw [written,assign]
  split
  · subst j;exact z.symm
  rfl

theorem Link.real (l : Link) (h : run x 8 1=b) : l.issued x b=run x l.time := by
  have e : assign (run x 8) 1 b=run x 8 := by
    funext j
    rw [assign]
    split
    · subst j;exact h.symm
    rfl
  rw [issued,e,l.times.1,run_add]

end Rule30.Quad.Command.Stream
