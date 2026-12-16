import Rule30.HiddenTileHollyApexSocketRun
import Rule30.ForwardLoomBobbinDepth

/-! Four X/Y records and one literal zero in Bobbin's fixed program.
The first sweep complements the four records. The second yields
the variable-length printed queue. The station uses one label for
equal tapes whenever they coalesce. -/
namespace Rule30.TagRelay.Apex.Bank.Extra
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source consume blank five)
open ForwardLoom.Bobbin.Fifo (load printed scan turns)
open ForwardLoom.Bobbin.Fifo.Depth (Open survives)
set_option maxRecDepth 6000
set_option maxHeartbeats 25000000

def input (v : Nibble) := ForwardLoom.Bobbin.Fifo.load (Socket.bits v)
def atPop (v : Nibble) := line source (input v)
def date (k : Nat) := 45+5*k
def tape (v : Nibble) : Nat → Word
  | 0 => consume (false::printed (Socket.bits v))
  | k+1 => consume (tape v k)

theorem first (v : Nibble) :
    atPop v 20=false::queue (turn v 4) ∧ atPop v 40=false::printed (Socket.bits v) := by
  decide +revert +kernel

theorem exact (v : Nibble) (k : Nat) : atPop v (date k)=tape v k := by
  induction k with
  | zero =>
    have h := five (input v) 8
    exact h.trans (congrArg consume (first v).2)
  | succ k ih =>
    rw [tape,←ih]
    rw [date,date,show 45+5*(k+1)=5*((9+k)+1) by omega,show 45+5*k=5*(9+k) by omega]
    exact five _ _

theorem earliest (v : Nibble) (n : Nat) (l : n<45) : atPop v n≠[] := by
  intro e
  have h := blank _ n (44-n) e
  rw [Nat.add_sub_of_le (by omega)] at h
  exact (by decide +kernel : ∀i : Nibble,atPop i 44≠[]) v h

abbrev Change := Nibble × Nibble
def idle : Change := (0,0)
def rules : Nat → Change × Change
  | 0 => ((2,0),(10,8))
  | 1 => ((5,1),(6,0))
  | 2 => ((14,0),idle)
  | 3 => ((13,0),idle)
  | 4 => ((11,0),idle)
  | 5 => ((7,0),idle)
  | 16 => ((12,0),idle)
  | 17 => ((9,0),idle)
  | 18 => ((3,0),idle)
  | _ => (idle,idle)

def replace (p : Change) (v : Nibble) := if v=p.1 then p.2 else v
def update (k : Nat) (v : Nibble) := replace (rules k).2 (replace (rules k).1 v)
def active (k : Nat) (v : Nibble) := decide (v=0) || !(tape v k).isEmpty

/-- The hardware redirects labels only when their five-pop successors
are identical, preserving the full queue through block 28. -/
theorem merges (k : Fin 19) (v : Nibble) :
    active k.val v=true →
      tape (update k.val v) (k.val+1)=consume (tape v k.val) ∧
      active (k.val+1) (update k.val v)=true := by decide +revert +kernel

def label (v : Nibble) : Nat → Nibble
  | 0 => v
  | k+1 => update k (label v k)

theorem correct (v : Nibble) (k : Nat) (l : k≤19) :
    tape (label v k) k=atPop v (date k) ∧ active k (label v k)=true := by
  induction k with
  | zero => exact ⟨(exact _ _).symm,(by decide +kernel : ∀i : Nibble,active 0 i=true) v⟩
  | succ k ih =>
    obtain ⟨e,f⟩ := ih (by omega)
    obtain ⟨g,h⟩ := merges ⟨k,l⟩ (label v k) f
    exact ⟨g.trans ((congrArg consume (e.trans (exact v k))).trans (exact v (k+1)).symm),h⟩

theorem done (v : Nibble) (k : Nat) (l : k≤19) :
    label v k=0 ↔ atPop v (date k)=[] := by
  obtain ⟨e,f⟩ := correct v k l
  constructor
  · intro a
    rw [←e,a,←exact]
    exact blank _ 45 (5*k) (by rfl)
  intro a
  rw [active,e,a] at f
  simpa using f

end Rule30.TagRelay.Apex.Bank.Extra
