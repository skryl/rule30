import Rule30.BobbinRelayAlarm

/-!
At every trial through the first request, the current program bit
arrives at the same site. A returned head bit and that command decide
what is written to the ring. The complement of the decision occupies
site 7 after one return, and both polarities occur after two returns.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word)
open Lanes (timed arrival)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 750000

def turn (k : Nat) := period*(3*k)
def contact (k : Nat) := turn k+64012
def start (b : Bool) (k : Nat) := run (template b k) (turn k)
def code (b : Bool) : Value := if b then 2 else 3
def second (b : Bool) : Value := if b then 4 else 1
def program (b : Bool) (k : Nat) : Station.Program := if b then testAt k else repeatN

variable {w : Word} {k i t : Nat} {x : Row} {b : Bool}

theorem plate (b : Bool) (k : Nat) :
    Station.Ready (template b k) (program b k) 0 0 := by
  cases b
  · exact Tag.baseReady
  exact Lanes.prepared k

theorem now (b : Bool) (k : Nat) : program b k (3*k)=b := by
  cases b <;> simp [program,testAt,repeatN]

theorem running (b : Bool) (k : Nat) :
    state (maps (program b k)) 0 0 (3*k)=0 := by
  cases b
  · exact (Station.cycle 0 k).1
  exact (beforeTest k _ (Nat.le_refl _)).trans (Station.cycle 0 k).1

theorem rightDeck (b : Bool) (k : Nat) :
    deck (program b k) (3*k+1)=deck repeatN 0 := by
  have m (l : Nat) : Lanes.Common (program b k) repeatN (3*k+1) 0 l := by
    intro j _
    cases b <;> simp [program,testAt,repeatN,show 3*k+1+j≠3*k by omega]
  funext j
  by_cases h : j<0
  · exact Lanes.locked (m (-j).toNat) _ (by unfold Lanes.extent;omega) h
  simp [deck,h]

theorem stage (b : Bool) (k : Nat) : Round (start b k) 0 b (deck repeatN 0) := by
  have g := ((plate b k).after (3*k)).round
  rw [running,Nat.zero_add,now,rightDeck] at g
  exact g

theorem zeroPin (b : Bool) (k : Nat) : pin (template b k) (3*k)=false := by
  have h : queue (program b k) 0 0 (3*k)=4 := by rw [queue,running];rfl
  rw [(plate b k).contact _ (.inl h),((plate b k).slots _).1,h]
  rfl

theorem installed (g : Clear w k) :
    Lanes.bit (row w) (3*k)=(!letter w k) ∧ pin (row w) (3*k)=false ∧
    admit (row w) (letter w k) (3*k)=(!letter w k) := by
  have h := (plate (letter w k) k)
  have a := Lanes.operation h (3*k)
  rw [Nat.zero_add,now] at a
  have z : queue (program (letter w k) k) 0 0 (3*k)=4 := by rw [queue,running];rfl
  have u := h.headGate _ (.inl z)
  rw [Nat.zero_add,now,zeroPin] at u
  refine ⟨?_,?_,?_⟩
  · rw [Lanes.bit,localRow g (by rw [address];unfold period;omega)]
    exact a
  · rw [pin,localRow g (by rw [address];unfold period;omega)]
    exact zeroPin _ _
  rw [admit,localRow g (by rw [address];unfold period;omega),
      localRow g (by rw [address];unfold period;omega)]
  unfold admit at u
  rw [u]
  cases letter w k <;> rfl

theorem back (b : Bool) (k : Nat) :
    Station.Ready (run (start b k) period) repeatN 0 (code b) := by
  have e : Station.next b 0=code b := by cases b <;> rfl
  rw [←e]
  exact (stage b k).returns

theorem later (b : Bool) (k : Nat) :
    Station.Ready (run (start b k) (period+period)) repeatN 1 (second b) := by
  have e : Station.next (repeatN 0) (code b)=second b := by cases b <;> rfl
  rw [run_add,←e]
  exact (back b k).advance

theorem output (g : Clear w k) :
    run (row w) (turn k+period) 7=(!letter w k) ∧
    run (row w) (turn k+period+period) 4=letter w k ∧
    run (row w) (turn k+period+period) 7=(!letter w k) := by
  have h := (back (letter w k) k).cells.2.2
  have a := (later (letter w k) k).cells
  rw [start,←run_add] at h
  rw [start,←run_add,←Nat.add_assoc] at a
  rw [localRow g (by rw [address];unfold turn period;omega),
      localRow g (by rw [address];unfold turn period;omega),
      localRow g (by rw [address];unfold turn period;omega),h,a.1,a.2.2]
  cases letter w k <;> decide

theorem returns (g : Clear w k) :
    secondSlot (row w) (3*k+3)=admit (row w) (letter w k) (3*k) := by
  have h := plate (letter w k) k
  have e := h.readback (3*k)
  rw [Nat.zero_add,now,(h.shift (3*k+3)).1] at e
  have z := h.headGate (3*k) (.inl (by rw [queue,running];rfl))
  rw [Nat.zero_add,now,zeroPin] at z
  rw [(installed g).2.2,secondSlot,localRow g (by rw [address];unfold period;omega)]
  rw [secondSlot,z] at e
  rw [e]
  cases letter w k <;> rfl

theorem previous (g : Clear w (k+2)) :
    admit (row w) false (3*k+2)=pin (row w) (3*(k+2)) := by
  have h := plate (letter w (k+2)) (k+2)
  have a := h.readback (3*k+2)
  have z := h.contact (3*(k+2)) (.inl (by rw [queue,running];rfl))
  have u : program (letter w (k+2)) (k+2) (0+(3*k+2))=false := by
    cases letter w (k+2) <;> simp [program,testAt,repeatN,show 3*k+2≠3*(k+2) by omega]
  rw [show 3*k+2+4=3*(k+2) by omega,u,←z] at a
  simp only [admit,Bool.false_eq_true,if_false,pin] at a ⊢
  rw [localRow g (by rw [address];unfold period;omega),
      localRow g (by rw [address];unfold period;omega)]
  exact a.symm

end Rule30.ForwardLoom.Bobbin.Relay
