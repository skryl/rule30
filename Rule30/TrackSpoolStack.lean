import Rule30.TrackSpoolLanes

/-! Arbitrarily many independently chosen input pairs. A pair 0b
contributes a 12-bit script followed by either 12 or 36 bits.
Read all pieces of the resulting Y, X and Y tapes in order.
Only the input width is given to the observer. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window
set_option Elab.async false
set_option maxRecDepth 4000

def decoded (bs : Word) := bs.flatMap Choice.opening
def source (bs : Word) := Weave.start table (true,decoded bs)
def stable (s : Config) (n : Nat) :=
  ∀ i,i≤n → (Code.epoch s i).phase=Weave.slot true

def read (x : Row) (z : Int) (k : Nat) (v : Bool) : Nat → Config
  | 0 => source []
  | n+1 => append (sample x z k v) (read x (z+pitch) k v n).tape

theorem blank (n : Nat) : Code.epoch (source []) n=source [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Code.epoch,ih];rfl

theorem empty (n : Nat) : stable (source []) n := by
  intro i _
  rw [blank];rfl

theorem aligned (b : Bool) : stable (program (some b)) 3 := by
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem split (b : Bool) (bs : Word) :
    source (b::bs)=append (program (some b)) (source bs).tape := by
  have h : source (b::bs)=
      (⟨Weave.slot true,Weave.input (Choice.opening b)++Weave.input (decoded bs)⟩ : Config) := by
    change (⟨Weave.slot true,Weave.input (Choice.opening b++decoded bs)⟩ : Config)=_
    rw [Weave.input,List.flatMap_append];rfl
  rw [h]
  cases b <;> rfl

theorem together {p q : Config} {n : Nat} (a : stable p n) (b : stable q n) (i : Nat)
    (l : i≤n) :
    Code.epoch (append p q.tape) i=append (Code.epoch p i) (Code.epoch q i).tape := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Code.epoch,ih (by omega)]
    have e : (Code.pass (Code.epoch p i)).phase=(Code.epoch q i).phase :=
      (a (i+1) l).trans (b i (by omega)).symm
    have f : (Code.pass (Code.epoch q i)).phase=(Code.epoch q i).phase :=
      (b (i+1) l).trans (b i (by omega)).symm
    exact Window.combine _ _ e f

theorem fixed {p q : Config} {n : Nat} (a : stable p n) (b : stable q n) :
    stable (append p q.tape) n := by
  intro i l
  rw [together a b i l]
  exact a i l

theorem phased (bs : Word) : stable (source bs) 3 := by
  induction bs with
  | nil => exact empty 3
  | cons b bs ih => rw [split];exact fixed (aligned b) ih

theorem stackView {x : Row} {z : Int} {bs : Word} (h : Ready x z bs)
    (k : Nat) (v : Bool) (l : 2*k+v.toNat≤3) :
    read x z k v bs.length=Code.epoch (source bs) (2*k+v.toNat) := by
  induction bs generalizing z with
  | nil => rw [blank];rfl
  | cons b bs ih =>
    have p : through (some b) (2*k+v.toNat) := by
      cases b
      · exact Nat.le_trans l (by decide)
      trivial
    rw [split,together (aligned b) (phased bs) _ l,List.length_cons,read,ih (tailReady h),
      sampleLocal (head h) _ _ (by omega),lane,orbit _ _ _ _ p]

theorem three (bs : Word) (z : Int) (k : Nat) (v : Bool) (l : 2*k+v.toNat≤3) :
    read (place z bs) z k v bs.length=
      iterateSource CTS.next (source bs) (Code.elapsed (source bs) (2*k+v.toNat)) := by
  rw [stackView (ready _ _) _ _ l,Code.source]

end Rule30.TrackSpool.Lanes
