import Rule30.DrumPocketPort

namespace Rule30.MovingReel.Pocket
open ThreadPair (Slot size token front backBit turn evolve act after site shield normal)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

/-! Finite sequences on one orbit. The final western field is free.
In the ordinary schedule each tick is a Rule 30 update. -/
open ThreadPair (move carry plain block position pin tap)
abbrev Program := Nat → Op
abbrev Edits := Nat → Bool

def rail (f : Program) (p : Row) (i : Nat) : Nat → Row
  | 0 => p
  | n+1 => field (f i) (rail f p (i+1) n)

def entry (f : Program) (p : Row) (n : Nat) (a b : Bool) :=
  base (boot (rail f p 0 n) a b)

def bits (f : Program) (d : Edits) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | k+1 =>
    let s := bits f d a b k
    transfer (f k) (d k) s.1 s.2

def signal (f : Program) (d : Edits) (a b : Bool) (k : Nat) :=
  output (f k) (bits f d a b k).1

def edits (f : Program) (d : Edits) : Edits := fun i=>flip (f i) (d i)

variable (f : Program) (p : Row) (n : Nat) (a b : Bool) (d : Edits) {k : Nat}

theorem progress (l : k≤n) :
    Ready (carry (entry f p n a b) (edits f d) k) (rail f p k (n-k))
      (bits f d a b k).1 (bits f d a b k).2 := by
  induction k with
  | zero =>
    rw [carry,bits,Nat.sub_zero]
    exact beginAt (rail f p 0 n) a b
  | succ k ih =>
    have g := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega,rail] at g
    rw [carry,bits]
    exact g.active (d k)

theorem atPort (l : k<n) :
    let z := carry (entry f p n a b) (edits f d) k
    z (-1)=signal f d a b k ∧ run z 7 0=(!(signal f d a b k)) ∧
      run z 8 (-1)=signal f d a b k := by
  have h := progress f p n a b d (show k≤n by omega)
  rw [show n-k=n-(k+1)+1 by omega,rail] at h
  exact h.read

theorem noEdits (f : Program) : edits f plain=plain := by
  funext i
  simp [edits,plain,flip]

theorem ports (l : k<n) :
    let z := entry f p n a b
    pin z k=signal f plain a b k ∧
      run z (39*k+7) (position k)=(!(signal f plain a b k)) ∧
      tap z k=signal f plain a b k := by
  have h := atPort f p n a b plain l
  dsimp only at h
  rw [noEdits,ThreadPair.motion,block,view_run,view_run,
    view,view,view,←run_add,←run_add,Int.add_zero] at h
  exact h

theorem orbit (l : k<n) :
    let z := boot (rail f p 0 n) a b
    run z (95+39*k) (-44-18*(k:Int))=signal f plain a b k ∧
    run z (102+39*k) (-43-18*(k:Int))=(!(signal f plain a b k)) ∧
    run z (103+39*k) (-44-18*(k:Int))=signal f plain a b k := by
  have h := ports f p n a b l
  dsimp only [entry,pin,tap] at h
  rw [align,view_run,view_run,view_run,view,view,view,←run_add,←run_add,←run_add,
    show (-43:Int)+(position k-1)= -44-18*(k:Int) by unfold position;omega,
    show (-43:Int)+position k= -43-18*(k:Int) by unfold position;omega,
    show 95+(39*k+7)=102+39*k by omega,show 95+(39*k+8)=103+39*k by omega] at h
  exact h

end Rule30.MovingReel.Pocket
