import Rule30.LampStopShuttleRows
import Rule30.Cascade

/-!
Return the whole data part of the trit input on one row at precisely
the time the computed parity is present in the live register. Pairs
of swap packets preserve the register while we wait. The wait is a
function of the number of slots alone. The last swap generates the
original alarm polarity. This construction pays an exponential cost.
-/
namespace Rule30.LampStop.Sail
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def slots (l : Nat) := 2*(l+1)
def span (l : Nat) := 2608*slots l+16
def cycle (l : Nat) := 2^span l
def half (l j : Nat) := (j+1)*cycle l
def checkpoint (l j : Nat) := 2*half l j
def ticks (l j : Nat) := 216*checkpoint l j
def delay (l j : Nat) := half l j-4*slots l
def width (l n : Nat) := checkpoint l n+1
def idle (k : Nat) : Commands := List.replicate (2*k) 0
def sectionAt (bs : Word) (j : Nat) := Shuttle.script (Shuttle.stream bs) ++ idle (delay bs.length j)
def commands (bs : Word) (n : Nat) : Commands := sectionAt bs n ++ [0]
def loader (n : Nat) : Loader := fun bs => (stateBit true,commands bs n)
def code (n : Nat) := encoding (loader n)
def date (l n : Nat) := 216*width l n+21

theorem enough (l j : Nat) : 4*slots l≤half l j := by
  have h := Nat.lt_two_pow_self (n:=span l)
  rw [half,Nat.succ_mul j (cycle l),cycle]
  unfold span at *;omega

theorem later (l j : Nat) : checkpoint l j<checkpoint l (j+1) := by
  have t : 0<cycle l := Nat.two_pow_pos _
  unfold checkpoint half
  rw [Nat.succ_mul (j+1)];omega

theorem split {j n l : Nat} (a : j≤n) : delay l j≤delay l n := by
  have g := Nat.mul_le_mul_right (cycle l) (Nat.succ_le_succ a)
  exact Nat.sub_le_sub_right g _

theorem size (bs : Word) (j : Nat) : (sectionAt bs j).length=checkpoint bs.length j := by
  have := enough bs.length j
  rw [sectionAt,List.length_append,Shuttle.extent,Shuttle.length,idle,List.length_replicate]
  unfold checkpoint delay slots at *;omega

theorem full (bs : Word) (n : Nat) : (commands bs n).length=width bs.length n := by
  rw [commands,List.length_append,size];rfl

theorem more {j n : Nat} (bs : Word) (a : j≤n) :
    commands bs n=sectionAt bs j ++ (idle (delay bs.length n-delay bs.length j) ++ [0]) := by
  have p := split (l:=bs.length) a
  rw [commands,sectionAt,sectionAt,←List.append_assoc,List.append_assoc (Shuttle.script _) (idle _) (idle _),
    idle,idle,idle,List.replicate_append_replicate,show 2*delay bs.length j+
      2*(delay bs.length n-delay bs.length j)=2*delay bs.length n by omega]

theorem wait (k : Nat) (p : Bool) : trit.execute (stateBit p) (idle k)=stateBit p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [idle,Nat.mul_succ,←List.replicate_append_replicate,Machine.execute_append,←idle,ih]
    cases p <;> rfl

theorem phase (bs : Word) (j : Nat) :
    trit.execute (stateBit true) (sectionAt bs j)=stateBit (Shuttle.parity bs) := by
  rw [sectionAt,Machine.execute_append,Shuttle.cursor,wait]

theorem terminal (bs : Word) (n : Nat) :
    trit.execute (stateBit true) (commands bs n)=stateBit (!Shuttle.parity bs) := by
  rw [commands,Machine.execute_append,phase]
  cases Shuttle.parity bs <;> rfl

theorem mounted (n : Nat) (bs : Word) :
    Shuttle.Ready ((code n).row bs) (width bs.length n) 0 (Shuttle.stream bs) := by
  rw [←full]
  exact Shuttle.mounted (loader n) bs (idle (delay bs.length n)++[0])
    (by simp only [loader,commands,sectionAt,List.append_assoc])

theorem loaded (n : Nat) (bs : Word) :
    Loom.Trail ((code n).row bs) (width bs.length n) 0 (stateBit true) (commands bs n) := by
  rw [←full]
  exact Loom.preparedTrace (loader n) bs

def post (l n j : Nat) := origin (width l n-checkpoint l j)

theorem register {j n : Nat} (a : j≤n) (bs : Word) :
    Has (run ((code n).row bs) (ticks bs.length j))
      (post bs.length n j) 16 (trit.state (stateBit (Shuttle.parity bs))) := by
  have h := (loaded n bs).read _ _ (more bs a)
  rw [phase,size,Nat.zero_add] at h
  exact h.reg

theorem train (bs : Word) (n t : Nat) :
    pulse.fires (run ((code n).row bs) t) ↔ date bs.length n≤t ∧
    (t-date bs.length n)%17=0 ∧ Halts CTS.next CTS.halted (Shuttle.source bs) := by
  have u := activated (loader n) bs _ (terminal bs n) t
  rw [Shuttle.halts]
  simp only [loader,full,Shuttle.parity,Bool.not_eq_true',decide_eq_false_iff_not] at u
  rw [show bs.count false%2=1 ↔ ¬bs.count false%2=0 by omega]
  exact u

theorem detects (bs : Word) (n : Nat) :
    pulse.eventually ((code n).row bs) ↔ Halts CTS.next CTS.halted (Shuttle.source bs) := by
  constructor
  · rintro ⟨t,h⟩;exact ((train _ _ _).mp h).2.2
  exact fun h => ⟨date bs.length n,(train _ _ _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

theorem common (n : Nat) (bs cs : Word) (h : bs.length=cs.length) (i : Int)
    (l : i≤ -216*(width bs.length n:Int)) : (code n).row bs i=(code n).row cs i := by
  apply independent
  · simp only [loader,full,h]
  · simp only [loader,full];omega

end Rule30.LampStop.Sail
