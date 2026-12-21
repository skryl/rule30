import Rule30.BobbinLogicReturnCyclerRelayDispatch

/-! An unbounded suffix after a live choice. A bank of ordinary counters
is supplied once. The updated first result writes the increment rate of
each counter. No number of subsequent turns occurs in the initial word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Rates
open Action (rep)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 18000

structure Register where
  value : Nat
  rate : Bool → Nat

def mark (j : Nat) (d : Digit) := ticks 1 j ++ [d]
def block (j r : Nat) := rep (mark j 0) r ++ mark j 2

def cells (j : Nat) (b : Bool) : List Register → Tape
  | [] => []
  | a::v => ticks 1 a.value ++ (block j (a.rate b) ++ cells j b v)

/-- The first marker carries the reference age. -/
def bank (j : Nat) (b : Bool) (v : List Register) := block j 0 ++ cells j b v

def wire (tail : Bool → Tape) (r : Bool → Nat) : List Register → ArrayCode
  | [] => .last fun b => ⟨1, Drift.convert [1] [4] (block 0 (r b) ++ tail b)⟩
  | a::v => .more (fun b => Drift.convert [1] [1] (block 0 (r b)))
      a.value (wire tail a.rate v)

def issue (tail : Bool → Tape) := wire tail (fun _ => 0)
def seed (k n : Nat) (v : List Register) := tape k n (issue (fun _ => []) v)

theorem armed (tail : Bool → Tape) (r : Bool → Nat) (b : Bool) (v : List Register) :
    (target b (wire tail r v)).write=1 ∧
    Sends [1] (target b (wire tail r v)).ones [4] (block 0 (r b) ++ cells 0 b v ++ tail b) := by
  induction v generalizing r with
  | nil =>
    rw [cells,List.append_nil]
    exact ⟨rfl,Drift.realizes _ _ _ rfl⟩
  | cons a v ih =>
    obtain ⟨t,g⟩ := ih a.rate
    have o : Sends [1] [0] [1] [1] := ⟨rfl,rfl⟩
    have l := Drift.realizes [1] [1] (block 0 (r b)) rfl
    rw [wire,target,pre,cells,List.append_assoc (block _ _),List.append_assoc (ticks _ _)]
    exact ⟨t,by rw [List.append_assoc];exact l.join ((Reel.copies o a.value).join g)⟩

theorem openBank (tail : Bool → Tape) (b : Bool) (v : List Register) :
    turn (target b (issue tail v))=⟨4,bank 0 b v ++ tail b⟩ := by
  obtain ⟨p,g⟩ := armed tail (fun _ => 0) b v
  change (target b (issue tail v)).write=1 at p
  change Sends [1] (target b (issue tail v)).ones [4] (bank 0 b v ++ tail b) at g
  have t := Scale.closes (p:=1) (q:=4) (i:=[1]) (a:=(target b (issue tail v)).ones)
    (by rw [g.1]; rfl)
  rw [turn,p]
  exact t.trans (by rw [g.2])

def frame : Tape := [4,4,4]

theorem constant (n : Nat) : Sends frame (ticks 1 n) frame (ticks 1 n) :=
  Reel.copies (show Sends frame [1] frame [1] from ⟨rfl,rfl⟩) n

theorem extend (d : Digit) (h : d=0 ∨ d=2) (j : Nat) :
    Sends frame (mark j d) frame (mark (j+1) d) := by
  have z : Sends frame [d] frame [1,d] := by rcases h with rfl|rfl <;> exact ⟨rfl,rfl⟩
  rw [mark,mark,Reel.ticks_add,List.append_assoc]
  exact (constant j).join z

theorem bump (r j : Nat) : Sends frame (block j r) frame (block (j+1) r) :=
  Sends.join (Scale.copies (extend 0 (.inl rfl) j) r) (extend 2 (.inr rfl) j)

theorem step (b : Bool) (j : Nat) (v : List Register) :
    Sends frame (cells j b v) frame (cells (j+1) b v) := by
  induction v with
  | nil => exact Sends.empty _
  | cons a v ih => exact (constant _).join ((bump _ _).join ih)

theorem advance (b : Bool) (v : List Register) (j : Nat) :
    turns ⟨4,bank 0 b v⟩ (3*j)=⟨4,bank j b v⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,turns.add,ih]
    have h := (bump 0 j).join (step b j v)
    have g := Scale.closes (p:=4) (q:=4) (i:=frame) (a:=bank j b v)
      (by rw [bank,h.1];rfl)
    rw [bank,h.2] at g
    exact g

variable {k n : Nat} {b : Bool}

theorem orbit (h : Hits k n b) (v : List Register) (j : Nat) :
    let w := seed k n v
    Fifo.read w (stamp w (6*k+42+3*j))=⟨4,bank j b v⟩ := by
  dsimp only
  rw [Fifo.exact,seed,tape,Energy.install,turns.add,show 6*k+42=time k+1 from rfl,
    turns,selected h,openBank,List.append_nil,advance]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Rates
