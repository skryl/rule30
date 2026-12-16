import Rule30.TrackChimeFrostNet

/-! The only binary input to each writer is one ordinary cell.
Two such writers can be grouped at each site on a light ray. -/
namespace Rule30.TrackChime.Frost
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire)
open Slate (Cell Message)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {p : CTS.Program}

theorem masked (s : Cell p) (m : Message p) (b : Bool) :
    Slate.advance s m (m.1.isSome && b)=Slate.advance s m b := by
  rcases m with ⟨a,x⟩
  cases a <;> rfl

theorem alive (s : Cell p) (m : Message p) (b : Bool) :
    (Slate.advance s m b).2.1.1.isSome=(m.1.isSome && !b) := by
  rcases m with ⟨a,x⟩
  cases a <;> cases b <;> rfl

theorem raised (s : Cell p) (m : Message p) (b : Bool)
    (h : (Slate.advance s m b).2.2=true) : (m.1.isSome && b)=true := by
  rcases m with ⟨a,x⟩
  cases a <;> cases b <;> simp [Slate.advance] at h ⊢

def stack (v : Nat → Message p) (f : Wire) : Nat → Cell p
  | 0 => blankCell p
  | n+1 => (Slate.advance (stack v f n) (v n) (f n)).1

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

def boot (n : Nat) : Message p :=
  Slate.inject p (Slate.partway (Slate.widthChain p w) (origin p w) n)
    (Slate.partway (Divider.parts p w) (origin p w) n)

def bit (j n : Nat) := sample (row p w) n j

def msg : Nat → Nat → Message p
  | 0 => boot p w
  | j+1 => fun n =>
    (Slate.advance (stack (msg j) (bit p w j) n) (msg j n) (bit p w j n)).2.1

def box (j : Nat) := stack (msg p w j) (bit p w j)
def fire (j n : Nat) := (Slate.advance (box p w j n) (msg p w j n) (bit p w j n)).2.2

theorem state (j n : Nat) :
    Slate.advance (box p w j n) (msg p w j n) (bit p w j n)=
      (box p w j (n+1),msg p w (j+1) n,fire p w j n) := by
  rw [msg]
  rfl

theorem active (j n : Nat) : (msg p w j n).1.isSome=on p w n j := by
  induction j with
  | zero =>
    rw [msg,boot,Slate.opened,Slate.message,Slate.on,on]
    cases Slate.start p w n <;> rfl
  | succ j ih => rw [msg,alive,ih];rfl

theorem actual (j n : Nat) (v : fire p w j n=true) : out p w j n=true := by
  rw [out,←active]
  exact raised _ _ _ v

def current : Net p (origin p w) where
  address := addr p w
  cell := box p w
  msg := msg p w
  gate := out p w
  fire := fire p w
  increasing := strict _ _
  zero := fun _ => rfl
  signal := fired _ _
  next := by
    intro j n
    rw [out,←active,masked]
    exact state _ _ _ _

def former : Net p (origin p w) where
  address := old p w
  cell := Slate.cell p w
  msg := fun j n => Slate.message p w j n
  gate := fun j n => Slate.out p w n j
  fire := Slate.fire p w
  increasing := strict _ _
  zero := Slate.cleared _ _
  signal := oldAt _ _
  next := by
    intro j n
    have g : (Slate.message p w j n).1.isSome=Slate.on p w n j := by
      rw [Slate.message]
      cases Slate.on p w n j <;> rfl
    rw [Slate.out,←g,masked]
    exact Slate.state _ _ _ _

theorem emitted (n : Nat) :
    (∃j,fire p w j n=true) ↔ ∃j,Slate.fire p w j n=true := by
  have h : (current p w).msg 0=(former p w).msg 0 := funext (Slate.opened p w)
  exact ⟨forward _ _ h n,forward _ _ h.symm n⟩

end Rule30.TrackChime.Frost
