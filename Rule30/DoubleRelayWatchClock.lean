import Rule30.DoubleRelayWatchInput

/-!
An alternative schedule on the same family of boards. All first-entry
rows have the same two head bits. Y is exactly the distance from the
rightmost one to a fixed site. Each tick the PC bit reverses and that
distance drops by one. The actual PC at zero selects the X operation.
-/
namespace Rule30.Two.Feedback.Five.Watch.Clock
open Layout Recurrent
open Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance (previous back)

def stage (a y : Nat) (r : Bool) : Config PC :=
  ⟨if r then .second else .first,a,y⟩

def leave (a : Nat) (q : Bool) : Config PC := ⟨if q then .test else .spin,a,0⟩

/-- A pair of possible head phases. One unary extension performs
    one inverse scan of each row and exchanges the phases. -/
def build (c : Layout) (a : Nat) : Nat → Bool → Row
  | 0,r => c.packet a r
  | n+1,r => previous (build c a n (!r))

def input (c : Layout) (a y : Nat) (r : Bool) : Row :=
  fun j => build c a (y+1) r (j-c.head (y+1))

variable {c : Layout} (a y : Nat) (r : Bool)

theorem change : step code (stage a (y+1) r)=stage a y (!r) := by
  cases r <;> rfl

theorem exit : step code (stage a 0 r)=leave a (!r) := by cases r <;> rfl
theorem takeExit : step code (leave a r)=final a r := by cases r <;> cases a <;> rfl

theorem alternate (n : Nat) : Layout.flip r (n+1)=Layout.flip (!r) n := by
  unfold Layout.flip
  split <;> split <;> first | omega | simp

theorem twice (n : Nat) : Layout.flip (Layout.flip r n) n=r := by
  unfold Layout.flip
  split <;> simp

variable (speed : c.beat=1)
include speed

theorem duration (n : Nat) : c.ticks n=n := by rw [mul,speed,Nat.one_mul]

theorem compile (n : Nat) : build c a n r=c.raw a (Layout.flip r n) n := by
  induction n generalizing r with
  | zero => rw [rawZero];rfl
  | succ n ih =>
    rw [build,ih,alternate,Layout.raw,Layout.raw,duration speed,duration speed,back]

theorem form : input c a y r=c.board a (Layout.flip r (y+1)) (y+1) := by
  unfold input Layout.board
  rw [compile a r speed]

theorem stepInput : run (input c a (y+1) r) 1=input c a y (!r) := by
  rw [form a _ _ speed,form a _ _ speed,alternate r (y+1)]
  simpa only [speed] using c.next a (Layout.flip (!r) (y+1)) (y+1)

theorem reach (i : Nat) (h : i≤y) :
    run (input c a y r) i=input c a (y-i) (Layout.flip r i) := by
  induction i generalizing r y with
  | zero => rfl
  | succ i ih =>
    cases y with
    | zero => omega
    | succ y =>
      rw [Nat.add_comm i,run_add,stepInput _ _ _ speed,ih _ _ (by omega),
        Nat.add_comm 1,Nat.succ_sub_succ_eq_sub,alternate]

theorem arrival : run (input c a 0 r) 1=c.board a (!r) 0 := by
  rw [form a _ _ speed]
  simpa only [speed] using c.next a (!r) 0

theorem fields :
    input c a y r (c.station-y-1)=r ∧ input c a y r (c.station-y)=true ∧
      (∀ j, c.station-y<j → input c a y r j=false) ∧
      (input c a y r c.station=true ↔ y=0) := by
  rw [form _ _ _ speed]
  have e : c.head (y+1)=c.station-y-1 := by rw [head,duration speed];omega
  have b := c.bit a (Layout.flip r (y+1)) (y+1)
  have g := c.top a (Layout.flip r (y+1)) (y+1)
  have t := c.far a (Layout.flip r (y+1)) (y+1)
  rw [e,duration speed,twice] at b
  rw [e,Int.sub_add_cancel] at g
  rw [e,Int.sub_add_cancel] at t
  refine ⟨b,g,t,?_⟩
  by_cases z : y=0
  · rw [show c.station=c.station-y by omega] at g
    simpa [z] using g
  rw [t _ (by omega)]
  simp [z]

theorem clock (fit : a<2^c.width) (ok : y+1≤c.capacity) (t : Nat) :
    detector.fires (run (input c a y r) t) ↔
      t=c.date (y+1) ∧ Layout.flip r y=false ∧ a=0 := by
  rw [form a y r speed,c.pulse _ fit _ ok]
  have h : Layout.flip r (y+1)=(!Layout.flip r y) := by
    rw [alternate]
    unfold Layout.flip
    split <;> simp
  simp [h]

theorem switch (w : 0<c.width) : toggle (input c a 0 r) (c.station-1)=input c a 0 (!r) := by
  rw [form a _ _ speed,form a _ _ speed,Layout.switch a _ speed w]
  rfl

theorem sourcePulse (fit : a<2^c.width) (ok : y+1≤c.capacity) (t : Nat) :
    detector.fires (run (input c a y false) t) ↔
      t=c.date (y+1) ∧ y%2=0 ∧ a=0 := by
  rw [clock a y false speed fit ok]
  by_cases h : y%2=0 <;> simp [Layout.flip,h]

end Rule30.Two.Feedback.Five.Watch.Clock
