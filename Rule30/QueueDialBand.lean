import Rule30.QueueDialPassageClock

/-!
Open a whole interval of consecutive Binary strobes, spaced 1,066
ordinary ticks apart. At each of them the same raw ray crosses a
different live veto. No receiver-side clock is supplied.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
open Tower.Sentry.Canal
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three)
open Compass.Pulse (Word)
open Flare.Focus.Path (live)

structure Band where
  cmd : Nat
  last : Nat
  count : Nat
  room : Nat
  wide : 5000+1066*(1+2*count)≤depth (cmd+1)
  late : depth (cmd+1)+6≤1066*last
  enough : depth (cmd+1)≤room

namespace Band
variable (a : Band)

def d := depth (a.cmd+1)
def pick (i : Nat) := elapsed a.d 0 % 2+2*i
def gap (i : Nat) := elapsed a.d (a.pick i)
def T := 1066*a.last-a.gap 0
def row := prep a.T a.room
def first := arrival a.T a.room+1
def time (i : Nat) := a.T+a.gap i
def position (i : Nat) := origin a.T a.room-↑a.d+↑(a.gap i)
def Correct (i : Nat) := ∀j,¬triple (trialAt a.row (a.time i) (a.position i)) j

theorem slot {i : Nat} (h : i≤a.count) : deep a.d (a.pick i) := by
  have b : 5000+1066*(1+2*a.count)≤a.d := a.wide
  unfold deep pick
  omega

theorem delay {i : Nat} (h : i≤a.count) : a.gap i+1066*i=a.gap 0 := by
  have b := dates _ _ (a.slot h)
  have c := dates _ _ (a.slot (Nat.zero_le _))
  unfold gap pick at *
  omega

theorem date {i : Nat} (h : i≤a.count) : a.time i+1066*i=1066*a.last := by
  have b : a.d+6≤1066*a.last := a.late
  have c := (valid _ _ (a.slot (Nat.zero_le _))).2.1
  have g : a.gap 0≤a.d+6 := by unfold gap;omega
  have q := a.delay h
  unfold time T
  omega

theorem even : a.T%2=0 := by
  have g := dates _ _ (a.slot (Nat.zero_le _))
  unfold T gap pick at *
  omega

theorem reached : ready a.row a.T a.room := stands _ _

theorem report : Watched.Control.Seven.Edge.Sound.Port.Vertical.first
    (three a.row) a.first := firstAlarm a.reached

theorem separate {i l : Nat} (f : i≤a.count) (g : l≤a.count) :
    a.position i+↑(1066*i:Nat)=a.position l+↑(1066*l:Nat) ∧
    a.time i+1066*i=a.time l+1066*l := by
  have r := a.delay f
  have s := a.delay g
  unfold position time
  omega

theorem raw {i : Nat} (h : i≤a.count) :
    a.time i+1<a.first ∧ run a.row (a.time i) (a.position i)=true ∧
    (∀j,trialAt a.row (a.time i) (a.position i) j=Tower.Sentry.Canal.clock j) ∧
    a.Correct i := by
  obtain ⟨r,s,t,u⟩ := pass a.reached (a.slot h) a.enough
  exact ⟨Nat.add_lt_add_right r 1,s,t,u⟩

def read (w : Word) :=
  Shift.clock (base a.T a.room a.even) 0 0 533 (by decide) (Binary.age 0 w)

theorem data (w : Word) : Binary.Loaded (a.read w) table :=
  Shift.loaded _ _ _ _ _ _ (loaded ..)

theorem ray (w : Word) (i : Nat) :
    (a.read w).tap (a.cmd+1)+↑(a.time i)=a.position i := by
  have e := tapping a.T a.room a.even (a.cmd+1)
  have b : 5000+1066*(1+2*a.count)≤(-ref.tap (a.cmd+1)).toNat := a.wide
  rw [read,Shift.tap,Nat.zero_add,Nat.mul_zero]
  unfold time position d depth
  omega

theorem clockData (w : Word) : (a.read w).P=1066 ∧ (a.read w).x=a.row := by
  simp only [read,Shift.clock,base,Shift.scale,Nat.mul_zero,run,row]
  decide

theorem control (w : Word) {i : Nat} (h : i≤a.count) :
    let c := a.read w
    let u := a.last-i
    c.P*u=a.time i ∧ c.row u (c.tap (a.cmd+1))=true ∧
    ∀j,¬triple (trialAt c.x (c.P*u) (c.tap (a.cmd+1)+↑(c.P*u))) j := by
  have q := a.date h
  have e : (a.read w).P*(a.last-i)=a.time i := by
    rw [(a.clockData w).1]
    omega
  dsimp only
  refine ⟨e,?_,?_⟩
  · rw [Fast.Clock.row,Ruler.frame,e,a.ray,(a.clockData w).2]
    exact (a.raw h).2.1
  rw [e,a.ray,(a.clockData w).2]
  exact (a.raw h).2.2.2

private theorem progress (c : Fast.Clock) (w : Word) (e : c.E=Binary.age 0 w)
    (b : Binary.Loaded c table) (l : live table w (a.cmd+1)) :
    let u := Binary.elapsed table w a.cmd
    let s := iterateSource CTS.next (CTS.initial table w) a.cmd
    Binary.State c s u ∧ Binary.parse c 6 (c.row u) a.cmd s.tape=true ∧
    (∃ k,0<k ∧ (∀d,Binary.Move c [3,3,0] (c.row u) d ↔ d=k) ∧
      u+k=Binary.elapsed table w (a.cmd+1) ∧ Binary.State c (CTS.next s) (u+k)) :=
  Binary.move b e l
theorem issued (w : Word) (l : live table w (a.cmd+1))
    (f : Binary.elapsed table w a.cmd≤a.last)
    (g : a.last≤Binary.elapsed table w a.cmd+a.count) :
    let c := a.read w
    let u := Binary.elapsed table w a.cmd
    let s := iterateSource CTS.next (CTS.initial table w) a.cmd
    Binary.State c s u ∧ Binary.parse c 6 (c.row u) a.cmd s.tape=true ∧
    (∃ k,0<k ∧ (∀d,Binary.Move c [3,3,0] (c.row u) d ↔ d=k) ∧
      u+k=Binary.elapsed table w (a.cmd+1) ∧ Binary.State c (CTS.next s) (u+k)) ∧
    c.row u (c.tap (a.cmd+1))=true ∧
    ∀j,¬triple (trialAt c.x (c.P*u) (c.tap (a.cmd+1)+↑(c.P*u))) j := by
  let u := Binary.elapsed table w a.cmd
  have q := a.control w (i:=a.last-u) (by unfold u;omega)
  dsimp only at q
  rw [show a.last-(a.last-u)=u by unfold u;omega] at q
  obtain ⟨s,h,m⟩ := a.progress (a.read w) w rfl (a.data w) l
  exact ⟨s,h,m,q.2⟩

end Band
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
