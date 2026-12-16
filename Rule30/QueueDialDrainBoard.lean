import Rule30.QueueDialDrainDates

/-! The timing input only translates one common board. Each
independent persistence bit changes one literal initial site.
All changes are strictly below the terminal Queue ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
open Corridor (Band table)
open Tower.Sentry.Canal
open Latch (translate move)
open Compass.Pulse (Word)
open Ruler (frame)

def signal (ys : Word) (i : Nat) := ys[i]?.getD false
def setAt (a : Band) (ys : Word) := Corridor.set a.row (signal ys)
def board (xs ys : Word) := setAt (band xs ys) ys

theorem none (ys : Word) :
    (∀i,signal ys i=false) ↔ Train.ones ys=0 := by
  induction ys with
  | nil => exact iff_of_true (fun i => by simp [signal]) rfl
  | cons b ys ih =>
    have e : (∀i,signal (b::ys) i=false) ↔ b=false ∧ ∀i,signal ys i=false := by
      refine ⟨fun h => ⟨h 0,fun i => h (i+1)⟩,?_⟩
      rintro ⟨q,g⟩ (_|i)
      · exact q
      exact g i
    rw [e,ih,Train.ones]
    cases b <;> simp [Bool.toNat]

theorem beyond (ys : Word) (i : Nat) (h : ys.length≤i) : signal ys i=false := by
  simp [signal,List.getElem?_eq_none h]

theorem positions (xs ys : Word) : (band xs ys).room =
    (layout xs.length ys.length 0).room+digits xs := by rfl

private theorem finiteShift {x : Row} (e : Tower.Sentry.Canal.Edge.Finite x) (z : Int) :
    Tower.Sentry.Canal.Edge.Finite (translate z x) := by
  obtain ⟨b,h⟩ := e
  exact ⟨b+z,fun i l => h (i-z) (by omega)⟩

set_option maxHeartbeats 50000 in
private theorem commonRow (a b : Band) (r : Nat) (q : a.T=b.T)
    (g : a.room=b.room+r) : a.row=translate (533*↑r) b.row := by
  unfold Band.row
  apply Tower.Sentry.Canal.Edge.unique (t:=b.T)
    (Tower.Sentry.Canal.Edge.bounded (Corridor.cap a.T a.room a.even))
  · apply finiteShift
    exact Tower.Sentry.Canal.Edge.bounded (Corridor.cap b.T b.room b.even)
  change run (Corridor.prep a.T a.room) b.T=
    run (translate (533*↑r) (Corridor.prep b.T b.room)) b.T
  rw [q,move,Corridor.restoration,Corridor.restoration]
  funext i
  rw [translate,translate,translate]
  apply congrArg Corridor.model
  unfold Corridor.origin Corridor.span
  omega

theorem common (xs ys : Word) :
    (band xs ys).row =
      translate (533*↑(digits xs)) (layout xs.length ys.length 0).row := by
  apply commonRow _ _ _ _ (positions xs ys)
  simp only [Band.T,Band.gap,Band.pick,Band.d,band,layout]

variable (a : Band) (ys : Word) (h : ys.length+a.d≤a.room)

theorem protectedRow (i : Int) (u : 533*↑ys.length≤i) :
    setAt a ys i=a.row i := by
  apply Corridor.outside
  intro j
  by_cases b : ys.length≤j
  · exact Or.inr (beyond ys j b)
  left
  unfold Corridor.pin
  omega

include h
theorem height :
    533*↑ys.length ≤ (Corridor.base a.T a.room a.even).tap (a.cmd+1) ∧
    533*↑ys.length ≤ Corridor.header a.T a.room := by
  have y := Corridor.tapping a.T a.room a.even (a.cmd+1)
  have b : 5000+1066*(1+2*a.count)≤a.d := a.wide
  unfold Corridor.header Corridor.origin Corridor.span at *
  unfold Band.d Corridor.depth at b h
  omega

theorem top : Fast.Top (setAt a ys) (Corridor.header a.T a.room) 20 := by
  intro i
  have b := (height a ys h).2
  rw [protectedRow a ys _ (by omega)]
  exact Corridor.cap a.T a.room a.even i

omit h
theorem west : Lower (setAt a ys) 0 0 :=
  Corridor.baseline (Corridor.margin a.reached) (signal ys)

def unit (h : ys.length+a.d≤a.room) : Fast.Clock where
  x := setAt a ys
  d := Corridor.header a.T a.room
  P := 2
  E := 0
  B := fun j => witness 0 (Corridor.header a.T a.room) (2^(1+j))
  H i g := (top a ys h).returns (k:=0) (P:=2) (by decide) i (by omega)
  L j := by
    have q := (west a ys).changed (Corridor.header a.T a.room) (1+j)
    rw [Nat.pow_add] at q ⊢
    exact q

def sender (h : ys.length+a.d≤a.room) (w : Word) :=
  Shift.clock (unit a ys h) 0 0 533 (by decide) (Binary.age 0 w)

include h
theorem unitData : Binary.Loaded (unit a ys h) table := by
  have q : (List.ofFn fun i : Fin (Fast.raw table).length =>
      (20:Nat).testBit i.val)=Fast.raw table := by decide +kernel
  apply Eq.trans _ q
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [unit]
  exact top a ys h i.val

theorem loaded (w : Word) : Binary.Loaded (sender a ys h w) table :=
  Shift.loaded _ _ _ _ _ _ (unitData a ys h)

theorem physical (w : Word) :
    (sender a ys h w).x=setAt a ys ∧ (sender a ys h w).P=1066 := by
  simp only [sender,Shift.clock,unit,Shift.scale,Nat.mul_zero,run]
  decide

theorem pin (w : Word) :
    (sender a ys h w).tap (a.cmd+1)=(a.read w).tap (a.cmd+1) := by
  rw [sender,Shift.tap,Band.read,Shift.tap,Nat.zero_add,Nat.mul_zero,Nat.mul_zero]
  rw [Int.natCast_zero,Int.add_zero,Int.add_zero]
  let c := Corridor.base a.T a.room a.even
  let j := c.tap (a.cmd+1)
  let t := 2*2^(a.cmd+1)
  have q : ∀i≥j,setAt a ys i=a.row i :=
    fun i u => protectedRow a ys i (Int.le_trans (height a ys h).1 u)
  have f : Rightmost (frame a.row t) a.row j := c.change _
  apply ((unit a ys h).change (a.cmd+1)).unique
  change Rightmost (frame (setAt a ys) t) (setAt a ys) j
  constructor
  · rw [Ruler.same q t _ (by omega),q _ (by omega)]
    exact f.1
  intro i l
  rw [Ruler.same q t _ (by omega),q _ (by omega)]
  exact f.2 i l

omit h
variable (xs : Word)

theorem room : ys.length+(band xs ys).d≤(band xs ys).room := by
  simp only [Band.d,band,layout]
  omega

def clock (xs ys : Word) := sender (band xs ys) ys (room ys xs) (input xs ys)

theorem enabled : Binary.Loaded (clock xs ys) table := loaded ..

theorem literal (i : Nat) (l : i<ys.length) :
    board xs ys (Corridor.pin i)=signal ys i := by
  have h := room ys xs
  exact Corridor.bit (Corridor.margin (band xs ys).reached) (signal ys) i (by omega)

theorem alarm :
    Crossing.read (board xs ys) ↔ Halts CTS.next CTS.halted (source xs (pad xs.length) ys) := by
  have h := room ys xs
  have e := ((band xs ys).switches (signal ys)
    (fun i hi => beyond ys i (by omega))).2
  exact e.trans ((none ys).trans (verdict ..).symm)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
