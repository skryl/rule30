import Rule30.ForwardLoomBendWheelRun

/-! The old head is read, the pending bit becomes the head, and the
fresh arrival replaces the pending bit. Two turns later the same raw
bit is reread by the physical child at the original station. -/
namespace Rule30.ForwardLoom.Bend.Wheel
open HiddenTile
open HiddenTile.Willow (Slot pair older newer)
open HiddenTile.Twig (Feed Rules state Strike)

def push (r : Rules) : Feed := fun k i => pair (newer i) (r k (older i) (newer i))
def head (x : Row) (k : Nat) := atTurn x k 16860
def waiting (x : Row) (k : Nat) := atTurn x k 16863
def child (x : Row) (k : Nat) := run (atTurn x k) 16075 1733
def fresh (x : Row) (k : Nat) := !(arrive x k 16868)

variable {x : Row} {f : Feed} {i : Slot} {n d j : Nat} {r : Rules}

theorem Ready.raw (g : Ready x f n i) (k : Nat) :
    run (atTurn x k) 15977 1640=head x k ∧ child x k=head x k := by
  have a := Twig.raw (g.after k).turn.home.start.window
  have b : Ivy.aperture (atTurn x k) 0 29=older (state f n i k) := a.2.2.1
  have c : Ivy.sampleAt (atTurn x k) 0=older (state f n i k) := a.2.2.2.1
  rw [head,child,(g.stored k).1]
  exact ⟨(Ivy.position _ 0).1.symm.trans b,(Ivy.position _ 0).2.symm.trans c⟩

theorem Ready.action (g : Ready x (push r) n i) (k : Nat) :
    head x (k+1)=waiting x k ∧
    arrive x k 16863=waiting x k ∧
    fresh x k=r (n+k) (child x k) (waiting x k) ∧
    waiting x (k+1)=fresh x k := by
  rw [fresh,head,waiting,waiting,(g.raw k).2,head,
    (g.stored (k+1)).1,(g.stored (k+1)).2,(g.stored k).1,(g.stored k).2,
    (g.received k).1,(g.received k).2,state,push,pair.left,pair.right,Bool.not_not]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Ready.reread (g : Ready x (push r) n i) (k : Nat) :
    child x (k+2)=fresh x k := by
  rw [(g.raw (k+2)).2,(g.action (k+1)).1,(g.action k).2.2.2]

theorem Ready.independent (g : Ready x (push r) n i) (k : Nat) (v : Bool) :
    let z := run (Wheel.write x k v) 11
    Ready z (push r) (n+k+1) (pair (waiting x k) v) ∧
    run z 16075 1733=waiting x k ∧ child z 1=v := by
  have w := g.write k v
  rw [state,push,pair.left,←(g.stored k).2] at w
  refine ⟨w,?_,?_⟩
  · have h := (w.raw 0).2
    rw [head,(w.stored 0).1,state,pair.left] at h
    exact h
  rw [(w.raw 1).2,(w.action 0).1,waiting,(w.stored 0).2,state,pair.right]

def mix (d : Nat → Bool) : Rules := fun k h _ => h ^^ d k
def stream (d : Nat → Bool) : Rules := fun k _ _ => d k

theorem recovered {d : Nat → Bool} (g : Ready x (push (mix d)) n i) (k : Nat) :
    (child x k ^^ child x (k+2))=d (n+k) := by
  rw [g.reread,(g.action k).2.2.1,mix]
  cases child x k <;> simp

theorem independent {d : Nat → Bool} (g : Ready x (push (stream d)) n i) (k : Nat) :
    fresh x k=d (n+k) ∧ child x (k+2)=d (n+k) := by
  rw [g.reread]
  exact ⟨(g.action k).2.2.1,(g.action k).2.2.1⟩

theorem veto {u : Nat → Bool} {b : Bool} (g : Ready x (push (mix u)) n (pair true b))
    (v : Strike d j) :
    let z := Twig.change (Ivy.machine x) d j intake
    z 12≠arrive x 0 16868 ∧ z 7=b ∧
    Admission z (pair b (u n)) (supply (push (mix u)) (n+1)) := by
  have h := g.turn.regenerate v
  rw [push,pair.right,mix,pair.left,Bool.false_xor] at h
  have w := h.values
  rw [pair.left,pair.right] at w
  have a := (g.received 0).2
  rw [state,state,Nat.add_zero,push,pair.left,mix,Bool.true_xor,pair.right,Bool.not_not] at a
  refine ⟨?_,w.1,h⟩
  rw [w.2,a]
  cases u n <;> decide

end Rule30.ForwardLoom.Bend.Wheel
