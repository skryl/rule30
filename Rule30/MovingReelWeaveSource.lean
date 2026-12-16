import Rule30.MovingReelWeave

/-!
The five internal residues come from ordinary appends. Locate the
first of them twice, including the phase, the full FIFO transition,
and the newly appended residue read in the next generation.
-/
namespace Rule30.MovingReel.Weave
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (lift digits decode)
open HiddenTile.Ivy.Fifo (Word)

def when (u : Data) (n i : Nat) := stamp (input u) (2+2*n+i)
def state (u : Data) (n i : Nat) := read (input u) (when u n i)
def offset (k : Nat) (c : Cell) := phase (width k c)

theorem arrival {u : Data} (h : equal u=true) (v : Data) :
    state (u++v) u.length 0=fresh v true := by
  rw [state,when,Nat.add_zero,ForwardLoom.Bobbin.Fifo.exact,turns.add,install,sweep,h];rfl

theorem issued {u : Data} (h : equal u=true) (c : Cell) (v : Data) :
    state (u++c::v) u.length 1=mid v c true := by
  rw [state,when,ForwardLoom.Bobbin.Fifo.exact,turns,turns.add,install,sweep,h]
  exact write _ _ _

theorem follow {u : Data} (h : equal u=true) (c : Cell) (v : Data) :
    state (u++c::v) u.length 2=fresh v (c.1 == c.2) := by
  rw [state,when,ForwardLoom.Bobbin.Fifo.exact,turns.add,turns.add,install,sweep,h,pair]
  simp [nextLive]

theorem phaseBefore (k : Nat) (c : Cell) (h : k=1 ∨ k=2) (x : Word) :
    (send 0 (digits (lift x++ahead k c))).write=offset k c := by
  rw [digits,List.map_append,←digits,←digits,send.append,(decode _).1]
  rcases c with ⟨a,b⟩
  rcases h with rfl|rfl <;> cases a <;> cases b <;> rfl

theorem command {k : Nat} {c : Cell} (h : k=1 ∨ k=2) {u : Data} {t : Nat}
    {x y : Word} {r : Digit}
    (g : read (input u) t=frame (lift x++ahead k c) y (register true r)) :
    ∃w,Bead.At (input u) t r (offset k c) w := by
  have m := Bead.command (t:=t) (u:=input u) (q:=0)
    (x:=digits (lift x++ahead k c)) (r:=r) (z:=Duo.strong r++digits y) g
  rw [phaseBefore _ _ h] at m
  exact ⟨_,m⟩

theorem writeOne (c : Cell) :
    put (offset 2 c) 1=[value c] ∧
    put (offset 1 c) (value c)=(if c.1==c.2 then [1] else []) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem commands {u : Data} (h : equal u=true) (c : Cell) (v : Data) :
    let w := u++c::v
    (∃x,Bead.At (input w) (when w u.length 0) 1 (offset 2 c) x) ∧
    (∃y,Bead.At (input w) (when w u.length 1) (value c) (offset 1 c) y) := by
  exact ⟨command (k:=2) (c:=c) (.inr rfl) (x:=lift (left v)++ahead 1 c)
    (y:=right (c::v)) (r:=1) (arrival h (c::v)),
    command (k:=1) (c:=c) (.inl rfl) (x:=left v)
      (y:=behind 1 c++lift (right v)) (r:=value c) (issued h c v)⟩

theorem erased (c : Cell) : value c=3 ↔ c.1≠c.2 := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> decide

end Rule30.MovingReel.Weave
