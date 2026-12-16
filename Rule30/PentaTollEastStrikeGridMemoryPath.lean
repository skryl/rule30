import Rule30.PentaTollEastStrikeGridControl

/-! A four-state packet carries a saved bit and a fresh bit. Select any
one of its four values for admission, or mute the slot. All four values
survive both launch sequences. A separately chosen truth table then
selects the bit to store for the following slot. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Memory
open HiddenTile
open ForwardLoom.B75
open Filter (Mask accepts)
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 6000

/-- Values 0 to 3 select a packet. Value 4 disables admission. -/
abbrev Select := Fin 5
/-- The sixth option writes and emits the same Boolean function. -/
abbrev Choice := Fin 6
abbrev Command := Choice × Mask
def matchesPacket (s : Select) (i : StrikePort.Digit) := decide (s.val=i.val)
def lead (s : Select) : Filter.Lead := [18,19,20,17,16][s.val]!

/-- Relabel the qualifying packet as 3. The disabled command keeps
the labels unchanged. The write table is relabeled the same way. -/
def swap (s : Select) (i : StrikePort.Digit) : StrikePort.Digit :=
  if h : s.val<4 then if i.val=s.val then 3 else if i=3 then ⟨s.val,h⟩ else i
  else i

def retarget (s : Select) (m : Mask) : Mask :=
  let v := fun i => (accepts m (swap s i)).toNat
  ⟨(v 0+2*v 1+4*v 2+8*v 3)%16,Nat.mod_lt _ (by decide)⟩

def earlyOps (s : Select) : List (Fin 8) := [
  [0,0,0,1,3,2,2,5],
  [0,0,0,0,6,7,1,4],
  [0,0,0,0,0,4,1,0],
  [0,0,0,1,3,1,6,2],
  [0,0,0,0,0,4,7,5]][s.val]!

def lateOps (m : Mask) : List (Fin 8) := [
  [4,6,3,7,3,2,6,3],
  [0,4,0,0,7,4,6,3],
  [0,6,6,4,7,4,6,3],
  [0,0,4,6,7,6,0,1],
  [0,0,4,6,5,7,6,4],
  [0,0,2,6,0,2,6,3],
  [0,1,5,6,0,2,7,5],
  [0,1,5,0,6,5,7,5],
  [0,0,4,6,5,5,6,3],
  [0,1,2,3,7,5,7,5],
  [0,1,0,5,7,5,7,5],
  [0,2,7,4,7,0,7,5],
  [0,0,4,6,3,7,0,3],
  [0,0,1,4,7,0,7,5],
  [0,3,0,7,0,7,1,5],
  [0,7,6,0,6,1,7,5]][m.val]!

def runOps (ops : List (Fin 8)) : List Strike.Cmd := ops.map (fun op => (op,0))
def early (s : Select) := runOps (earlyOps s)
def late (m : Mask) : List Strike.Cmd :=
  [(0,36),(0,21)] ++ List.replicate 15 (0,0) ++ runOps (lateOps m)

def start (i : Holly.Phase) := Meter.rotated 34 (Holly.Home.Nine.arrive i)
def middle (i : StrikePort.Digit) : Holly.Phase := [0,1,3,2][i.val]!
def last (b : Bool) : Holly.Phase := if b then 2 else 4

theorem retargeted (s : Select) (m : Mask) (i : StrikePort.Digit) :
    accepts (retarget s m) (swap s i)=accepts m i :=
  by decide +revert +kernel

theorem entered (s : Select) (i : StrikePort.Digit) :
    Filter.pin (lead s) i=matchesPacket s i ∧
    (Filter.phase (lead s) i=0 ↔ matchesPacket s i=true) ∧
    (matchesPacket s i=true → Meter.rotated 7 (middle (swap s i))=0) :=
  by decide +revert +kernel

theorem lengths (s : Select) (m : Mask) :
    Strike.elapsed (early s)=98296 ∧ Strike.elapsed (late m)=311336 :=
  by decide +revert +kernel

theorem align (s : Select) (i : StrikePort.Digit) :
    Strike.execute (early s) (start (Filter.phase (lead s) i))=middle (swap s i) :=
  by decide +revert +kernel

theorem update (m : Mask) (i : StrikePort.Digit) :
    Strike.execute (late m) (start (Meter.rotated 7 (middle i)))=last (accepts m i) :=
  by decide +revert +kernel

/-- With choice 5, an ordinary Boolean gate collapses the packet to
one bit immediately. Six empty preambles, operation 6 and operation 4
put the two cases on the ordinary paths for labels 0 and 3. -/
def echoOps := runOps [0,0,0,0,0,0,6,4]
def binary (b : Bool) : StrikePort.Digit := if b then 3 else 0
def selector (c : Command) : Select := ⟨c.1.val%5,Nat.mod_lt _ (by decide)⟩
def leader (c : Command) := if c.1=5 then Filter.ordinary c.2 else lead (selector c)
def emit (c : Command) (i : StrikePort.Digit) :=
  if c.1=5 then accepts c.2 i else matchesPacket (selector c) i
def firstOps (c : Command) := if c.1=5 then echoOps else early (selector c)
def index (c : Command) (i : StrikePort.Digit) :=
  if c.1=5 then binary (accepts c.2 i) else swap (selector c) i
def table (c : Command) : Mask := if c.1=5 then 8 else retarget (selector c) c.2

theorem echoes (b : Bool) :
    (Strike.image 0 b=0 ↔ b=true) ∧ (b=true → Meter.rotated 7 (middle (binary b))=0) ∧
    Strike.execute echoOps (start (Strike.image 0 b))=middle (binary b) ∧
    accepts 8 (binary b)=b := by decide +revert +kernel

theorem duration (c : Command) :
    Strike.elapsed (firstOps c)=98296 ∧ Strike.elapsed (late (table c))=311336 := by
  have h := lengths (selector c) (table c)
  exact ⟨by unfold firstOps;split;exact (by decide +kernel);exact h.1,h.2⟩

theorem layout (c : Command) (i : StrikePort.Digit) :
    Filter.pin (leader c) i=emit c i ∧
    (Filter.phase (leader c) i=0 ↔ emit c i=true) ∧
    (emit c i=true → Meter.rotated 7 (middle (index c i))=0) ∧
    Strike.execute (firstOps c) (start (Filter.phase (leader c) i))=middle (index c i) ∧
    accepts (table c) (index c i)=accepts c.2 i := by
  unfold leader emit firstOps index table
  by_cases h : c.1=5
  · rw [if_pos h,if_pos h,if_pos h,if_pos h,if_pos h,(Filter.normal c.2 i).2]
    exact ⟨(Filter.normal c.2 i).1,echoes _⟩
  rw [if_neg h,if_neg h,if_neg h,if_neg h,if_neg h]
  obtain ⟨a,b,d⟩ := entered (selector c) i
  exact ⟨a,b,d,align _ _,retargeted _ _ _⟩

end Rule30.Penta.Toll.East.StrikeGrid.Memory
