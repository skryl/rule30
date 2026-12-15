import Rule30.CompassGrowthCounterRaceGateDepth

/-!
Two disjoint fields in an otherwise periodic row. The east
contains an inverse-prepared impulse. At the terminal test
of a slow outward sweep it restores the ether except at the
very site being read. That site is the source of the return.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Quick.Seven.Library.Steer.Back (repair restore)
open Stop (detector)

structure Layout where
  x : Nat
  y : Nat
  pad : Nat
  timer : Nat
  deriving Repr,DecidableEq

def Layout.base (l : Layout) : Int := 858*↑l.pad
def Layout.dock (l : Layout) := l.base-Grid.east l.x
def Layout.length (l : Layout) := 2*l.pad+4*(l.y/3)
def Layout.close (l : Layout) := change (3*l.timer)
def Layout.alarm (l : Layout) := Rebound.limit l.length
def Layout.low (l : Layout) := right (3*l.timer)
def Layout.west (l : Layout) := lower (3*l.timer)
def Layout.day (l : Layout) := 572*l.y+7
def Layout.pin (l : Layout) := l.base+Rebound.pin l.y
def Layout.ray (l : Layout) := l.pin-↑l.day
def Layout.target (l : Layout) := Growth.replace (run ether l.day) l.pin true
def Layout.east (l : Layout) := repair ether l.day l.pin l.target
def Layout.initial (l : Layout) : Row := fun i => if i<0 then l.west i else l.east i
def Layout.row (l : Layout) (t : Nat) := run l.initial t

structure Valid (l : Layout) : Prop where
  positive : 0<l.y
  divisible : l.y%3=0
  away : 22*l.y+1≤l.pad
  inside : l.x≤l.pad
  timer : 2*l.pad≤l.timer

variable {l : Layout} {t : Nat}

theorem Layout.later (l : Layout) (t k : Nat) : run (l.row t) k=l.row (t+k) :=
  (run_add _ _ _).symm

theorem Layout.aim (l : Layout) :
    run l.east l.day=l.target ∧
    ∀t≤l.day,∀i>l.ray+↑t,run l.east t i=run ether t i :=
  restore (fun i h => if_neg (by omega))

theorem Valid.bounds (a : Valid l) :
    17<l.pin-32*↑l.day ∧ l.day+14≤l.close ∧ l.day<l.alarm := by
  have g := a.away
  have h := a.timer
  unfold Layout.pin Layout.day Layout.close Layout.alarm Layout.base
    Rebound.pin Rebound.limit Layout.length change
  omega

theorem Valid.bare (a : Valid l) (u : t≤l.day) {i : Int} (h : i≤17) :
    run l.east t i=run ether t i := by
  have g : Queue.Flare.Base (run (run l.east t) (l.day-t)) l.pin
      (12+39*↑l.day+l.pin) := by
    rw [←run_add,Nat.add_sub_of_le u,l.aim.1]
    intro j e
    rw [Layout.target,Growth.replace,if_neg (by omega),periodic]
    congr 1;omega
  have r := a.bounds.1
  rw [Queue.Flare.Back.past g i (by omega),periodic]
  congr 1;omega

theorem Valid.above (a : Valid l) (t : Nat) {i : Int} (h : l.low+↑t<i) :
    l.row t i=run l.east t i := by
  apply light_cone
  intro j g _
  rw [Layout.initial]
  split
  · rename_i p
    exact ((under (3*l.timer)).2 0 (Nat.zero_le _) j
      (by unfold Layout.low at h;omega)).trans (a.bare (Nat.zero_le _) (by omega : j≤17)).symm
  rfl

theorem Valid.until (a : Valid l) (h : t≤l.day) {i : Int} (e : i≤17) :
    l.row t i=run l.west t i := by
  have g := a.bounds.2.1
  induction t generalizing i with
  | zero =>
    rw [Layout.row,run,run,Layout.initial]
    split
    · rfl
    exact (a.bare (Nat.zero_le _) e).trans
      ((under (3*l.timer)).2 0 (Nat.zero_le _) i (by unfold right change;omega)).symm
  | succ t ih =>
    by_cases r : l.low+↑(t+1:Nat)<i
    · rw [a.above _ r,a.bare h e,Layout.west,(under _).2 _ (by unfold Layout.close at g;omega) _ r]
    have s : i≤11 := by unfold Layout.low right at r;unfold Layout.close at g;omega
    change step (l.row t) i=step (run l.west t) i
    rw [step,step,ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]

theorem Valid.contact (a : Valid l) :
    l.row l.day=Growth.replace (run l.west l.day) l.pin true := by
  have u := a.bounds.1
  have v := a.bounds.2.1
  funext i
  by_cases h : i≤17
  · rw [a.until (Nat.le_refl _) h,Growth.replace,if_neg (by omega)]
  have p : right (3*l.timer)+↑l.day<i := by unfold right;unfold Layout.close at v;omega
  rw [a.above _ p,l.aim.1,Layout.target,Growth.replace,Growth.replace,Layout.west,
      (under _).2 _ (by unfold Layout.close at v;omega) _ p]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
