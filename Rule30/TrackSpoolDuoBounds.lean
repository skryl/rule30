import Rule30.TrackSpoolDuoScreen

/-! Table sizes and controls are fixed at compile time. Two bits
at the first frame select the mode. The same first-panel method
applied to its leading shadow selects the following mode. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 1500000

def tag : Kind → Word
  | .halt => [false,false]
  | .localStep => [false,true]
  | .prefix => [true,false]
  | .broadcast => [true,true]
def untag : Word → Kind
  | [false,true] => .localStep
  | [true,false] => .prefix
  | [true,true] => .broadcast
  | _ => .halt
theorem tagged (k : Kind) : untag (tag k)=k := by cases k <;> rfl
theorem tagWidth (k : Kind) : (tag k).length=2 := by cases k <;> rfl

def states : List Q := [⟨false,false⟩,⟨true,false⟩,⟨false,true⟩,⟨true,true⟩]
def modes : List Mode := [⟨.halt,false⟩,⟨.halt,true⟩,⟨.localStep,false⟩,⟨.localStep,true⟩,
  ⟨.prefix,false⟩,⟨.prefix,true⟩,⟨.broadcast,false⟩,⟨.broadcast,true⟩]

theorem available (q : Q) : q∈states := by
  rcases q with ⟨a,b⟩;cases a <;> cases b <;> decide
theorem compiled (m : Mode) : m∈modes := by
  rcases m with ⟨k,g⟩;cases k <;> cases g <;> decide

variable {α : Type}

def bound (f : α → Nat) : List α → Nat
  | [] => 0
  | b::bs => max (f b) (bound f bs)
theorem enough (f : α → Nat) {t : α} {v : List α} (g : t∈v) : f t≤bound f v := by
  induction v with
  | nil => contradiction
  | cons s v ih =>
    rw [bound]
    rcases List.mem_cons.mp g with rfl|e
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

variable (a : Alphabet α) (c : Controller α)

def original : Table α := fun _ s => a.block c (a.program c) s
def initialMode : Table α := fun _ s => tag (label c s)
def nextMode (m : Mode) : Table α := fun q s => tag (headline c (expandAt a c m q.lo s))
def span (f : Table α) := bound (fun q => bound (fun s => (f q s).length) a.symbols) states
def peak (m : Mode) := max (span a (firstTable a c m))
  (bound (fun n => span a (secondTable a c m n)) modes)
def budget := bound (peak a c) modes
def radius := max 2 (max (span a (original a c)) (budget a c))+1

theorem sufficient {f : Table α} (e : span a f≤budget a c) : Fits f (radius a c) := by
  intro q s
  have d := enough (fun q => bound (fun s => (f q s).length) a.symbols) (available q)
  have b := enough (fun s => (f q s).length) (a.mem_symbols s)
  exact Nat.lt_succ_of_le (Nat.le_trans b (Nat.le_trans d (Nat.le_trans e
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))

theorem firstFits (m : Mode) : Fits (firstTable a c m) (radius a c) := by
  apply sufficient
  exact Nat.le_trans (Nat.le_max_left _ _) (enough (peak a c) (compiled m))

theorem secondFits (m n : Mode) : Fits (secondTable a c m n) (radius a c) := by
  apply sufficient
  exact Nat.le_trans (enough (fun n => span a (secondTable a c m n)) (compiled n))
    (Nat.le_trans (Nat.le_max_right _ _) (enough (peak a c) (compiled m)))

theorem initialFits : Fits (original a c) (radius a c) := by
  intro q s
  have d := enough (fun q => bound (fun s => (original a c q s).length) a.symbols) (available q)
  have b := enough (fun s => (original a c q s).length) (a.mem_symbols s)
  exact Nat.lt_succ_of_le (Nat.le_trans b (Nat.le_trans d
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))

theorem controlFits : Fits (initialMode c) (radius a c) := by
  intro q s
  rw [initialMode,tagWidth,radius];omega

theorem nextFits (m : Mode) : Fits (nextMode a c m) (radius a c) := by
  intro q s
  rw [nextMode,tagWidth,radius];omega

theorem opening {s : Sym α} (m : Mode) (j : s≠.junk) (v : List (Sym α)) :
    untag (nextMode a c m zero s)=headline c (nextFrame a c m (s::v)) := by
  rw [nextMode,tagged,nextFrame,walk]
  cases s with
  | junk => contradiction
  | _ => rfl

end Rule30.TrackSpool.Duo
