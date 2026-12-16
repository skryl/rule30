import Rule30.HiddenTileIvyTape

namespace Rule30.TagResidue

open HiddenTile.Ivy.Fifo (Word line cursor table tick takeOne)
variable {p : CTS.Program} {w : Word} {i j t k : Nat}

/-- Positions of the high bits modulo the table period, in FIFO
order, with the position at which the next bit will be appended. -/
structure State (p : CTS.Program) where
  write : Fin p.size
  ones : List (Fin p.size)
deriving DecidableEq, Repr

abbrev Tape (p : CTS.Program) := List (Fin p.size)

def advance (r : Fin p.size) := cursor p (r.val+1)

theorem advance_cursor (p : CTS.Program) (i : Nat) :
    advance (cursor p i)=cursor p (i+1) := Fin.ext (Nat.mod_add_mod ..)

def scan (q : Fin p.size) : Word → State p
  | [] => ⟨q,[]⟩
  | b::u =>
    let tail := scan (advance q) u
    ⟨tail.write,if b then q::tail.ones else tail.ones⟩

theorem join (q : Fin p.size) (u v : Word) :
    let a := scan q u
    let b := scan a.write v
    scan q (u++v)=⟨b.write,a.ones++b.ones⟩ := by
  dsimp only
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp only [List.cons_append,scan,ih,Bool.false_eq_true,
      ↓reduceIte]

def push (q r : Fin p.size) : State p := scan q (p.rules r)

def pop (s : State p) : State p :=
  match s.ones with
  | [] => s
  | r::u => let a := push s.write r
            ⟨a.write,u++a.ones⟩

def view (p : CTS.Program) (w : Word) (t : Nat) := scan (cursor p t) (line p w t)

theorem waitBit {v : Word} (e : line p w t=false::v) :
    view p w (t+1)=view p w t := by
  rw [view,view,tick,e,scan,advance_cursor]
  rfl

theorem highBit {v : Word} (e : line p w t=true::v) :
    view p w (t+1)=pop (view p w t) := by
  rw [view,view,tick,e,scan,advance_cursor]
  change scan _ (v++p.rules (cursor p t))=_
  rw [join]
  rfl

def after (s : State p) : Nat → State p
  | 0 => s
  | k+1 => pop (after s k)

def drains (s : State p) := ∃ k, (after s k).ones=[]

theorem afterStart (s : State p) (k : Nat) :
    after s (k+1)=after (pop s) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [after,ih,after]

theorem nextPop (s : State p) : drains (pop s) → drains s := by
  rintro ⟨k,h⟩
  exact ⟨k+1,by rw [afterStart];exact h⟩

theorem done (h : line p w t=[]) : drains (view p w t) := by
  exact ⟨0,by rw [after,view,h];rfl⟩

theorem earlier (t : Nat) (h : drains (view p w (t+1))) :
    drains (view p w t) := by
  cases e : line p w t with
  | nil => exact done e
  | cons b v =>
    cases b
    · rwa [waitBit e] at h
    rw [highBit e] at h
    exact nextPop _ h

end Rule30.TagResidue
