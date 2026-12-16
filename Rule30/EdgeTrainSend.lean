import Rule30.EdgeTrain

/-! Three consecutive bits on a slope-one ray. The autonomous
initial code uses three disjoint masks. The second experiment
assigns each bit separately when its turn comes. -/
namespace Rule30.EdgeTrain
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
variable {x y : Row} {a i : Int} {z v n t k : Nat} {b : Bool}

structure Triple where
  first : Bool
  second : Bool
  third : Bool
deriving DecidableEq, Repr

def Triple.get (w : Triple) (i : Nat) :=
  if i=0 then w.first else if i=1 then w.second else w.third

/-- This is the unmodified Rule 30 gate action on the three raw inputs.
Applying the same transformation a second time recovers the inputs. -/
def Triple.out (w : Triple) : Triple :=
  ⟨w.first,w.first ^^ w.second,w.first ^^ w.third⟩

theorem Triple.inverse (w : Triple) : w.out.out=w := by
  obtain ⟨a,b,c⟩ := w
  cases a <;> cases b <;> cases c <;> decide

def seed (w : Triple) :=
  0x203 + (if w.first then 8 else 0) + (if w.second then 48 else 0) +
    (if w.third then 384 else 0)

def pad := 0x3bd3

def one (w : Triple) := edit pad 3 w.first
def two (w : Triple) := edit (advance (one w)) 5 w.second
def three (w : Triple) := edit (advance (two w)) 7 w.third

/-- A common edge state, measured on tick 37. -/
def merged (w : Triple) := steps (three w) 35

theorem check (w : Triple) :
    (seed w).testBit 3=w.out.first ∧
    (advance (seed w)).testBit 5=w.out.second ∧
    (steps (seed w) 2).testBit 7=w.out.third ∧
    steps (seed w) 37=merged w.out ∧ steps (merged w) 8=merged w := by
  obtain ⟨a,b,c⟩ := w
  cases a <;> cases b <;> cases c <;> decide +kernel

abbrev Movie := Nat → Row

def startAt (n : Nat) : Int := 16+8*↑n
def delay (n : Nat) := 39+8*n
def emitter (n t : Nat) := startAt n+3+↑t

def free (n : Nat) (w : Triple) (tail : Row) : Movie :=
  run (root (startAt n) (seed w) tail)

def row0 (n : Nat) (w : Triple) (tail : Row) :=
  put (root (startAt n) pad tail) (emitter n 0) w.first

def row1 (n : Nat) (w : Triple) (tail : Row) :=
  put (step (row0 n w tail)) (emitter n 1) w.second

def row2 (n : Nat) (w : Triple) (tail : Row) :=
  put (step (row1 n w tail)) (emitter n 2) w.third

def assign (n : Nat) (w : Triple) (tail : Row) : Movie
  | 0 => row0 n w tail
  | 1 => row1 n w tail
  | t+2 => run (row2 n w tail) t

variable {w : Triple} {m : Movie}

def Sent (m : Movie) (n : Nat) (w : Triple) :=
  ∀t,t<3 → m t (emitter n t)=w.get t

theorem naturalSend (n : Nat) (w : Triple) (tail : Row) :
    Sent (free n w tail) n w.out := by
  intro t l
  have h := (start (startAt n) (seed w) tail).after t
  obtain ⟨a,b,c,_⟩ := check w
  unfold free
  rcases (by omega : t=0 ∨ t=1 ∨ t=2) with rfl|rfl|rfl
  · rw [emitter,show startAt n+3+↑(0:Nat)=startAt n-↑(0:Nat)+↑(3:Nat) by omega]
    exact (h.data 3 (by decide)).trans a
  · rw [emitter,show startAt n+3+↑(1:Nat)=startAt n-↑(1:Nat)+↑(5:Nat) by omega]
    exact (h.data 5 (by decide)).trans b
  rw [emitter,show startAt n+3+↑(2:Nat)=startAt n-↑(2:Nat)+↑(7:Nat) by omega]
  exact (h.data 7 (by decide)).trans c

theorem assignedSend (n : Nat) (w : Triple) (tail : Row) :
    Sent (assign n w tail) n w := by
  intro t l
  rcases (by omega : t=0 ∨ t=1 ∨ t=2) with rfl|rfl|rfl <;>
    simp [assign,row0,row1,row2,put,Triple.get,run]

theorem packed (n : Nat) (w : Triple) (tail : Row) :
    Edge (row2 n w tail) (startAt n-2) (three w) := by
  have h : Edge (row0 n w tail) (startAt n) (one w) := by
    rw [row0,show emitter n 0=startAt n+↑(3:Nat) by unfold emitter;omega]
    exact (start ..).replace 3 _
  have g : Edge (row1 n w tail) (startAt n-1) (two w) := by
    rw [row1,show emitter n 1=startAt n-1+↑(5:Nat) by unfold emitter;omega]
    exact h.forward.replace 5 _
  rw [row2,show emitter n 2=startAt n-1-1+↑(7:Nat) by unfold emitter;omega,
    show startAt n-2=startAt n-1-1 by omega]
  exact g.forward.replace 7 _

def Settled (m : Movie) (n : Nat) (w : Triple) :=
  ∀t,Edge (m (37+t)) (startAt n-37-↑t) (steps (merged w) t)

theorem naturalReady (n : Nat) (w : Triple) (tail : Row) :
    Settled (free n w tail) n w.out := by
  intro t
  have h := (start (startAt n) (seed w) tail).after (37+t)
  rw [steps_add,(check w).2.2.2.1,
    show startAt n-↑(37+t:Nat)=startAt n-37-↑t by omega] at h
  exact h

theorem assignedReady (n : Nat) (w : Triple) (tail : Row) :
    Settled (assign n w tail) n w := by
  intro t
  rw [show 37+t=35+t+2 by omega,assign,merged,←steps_add,
    show startAt n-37-↑t=startAt n-2-↑(35+t:Nat) by omega]
  exact (packed n w tail).after (35+t)

theorem same (n : Nat) (w : Triple) (left right : Row) (l : 37≤t)
    (p : i<startAt n-↑t+31) :
    free n w left t i=assign n w.out right t i := by
  have h := naturalReady n w left (t-37)
  have g := assignedReady n w.out right (t-37)
  rw [show 37+(t-37)=t by omega] at h g
  by_cases q : i<startAt n-37-↑(t-37:Nat)
  · rw [h.west _ q,g.west _ q]
  obtain ⟨j,v,r⟩ : ∃j : Nat,j<31 ∧ i=startAt n-37-↑(t-37:Nat)+↑j :=
    ⟨(i-(startAt n-37-↑(t-37:Nat))).toNat,by omega,by omega⟩
  rw [r,h.data _ v,g.data _ v]

end Rule30.EdgeTrain
