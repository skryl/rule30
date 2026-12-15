import Rule30.WatchHeadCanalSyncAlarm

/-! An odd multiple of a strobe preserves its changed taps. Here
thirteen ordinary period-two strobes give a common test phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
open Compass.Pulse (Word)
open Latch (translate)
open Fast (Clock Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
open Age.Writes (prog)

theorem odd (c : Clock) (j q : Nat) :
    c.row ((2*q+1)*2^j) (c.tap j)≠c.x (c.tap j) := by
  induction q with
  | zero => simpa using (c.change j).1
  | succ q ih =>
    let u := (2*q+1)*2^j
    have a := Bool.eq_not_of_ne (c.front (u+2^j) j).1
    have b := Bool.eq_not_of_ne (c.front u j).1
    have e : (2*(q+1)+1)*2^j=u+2^j+2^j := by
      rw [show 2*(q+1)+1=2*q+1+1+1 by omega,Nat.succ_mul,Nat.succ_mul]
    rw [e,a,b,Bool.not_not]
    exact ih

def input : Word → Word
  | [] => []
  | b::w => true::b::input w
def source (w : Word) := CTS.initial prog (input w)
def bottom (m : Nat) : Int := 27-41*↑(13*time m m+5:Nat)

theorem lead (n : Nat) : Lower field (27-41*↑n) (8+n) := by
  induction n with
  | zero =>
    intro j
    rw [field,translate,show 27-41*(↑(0:Nat):Int)-↑j-27=0-↑j by omega,Edge.safe.1]
  | succ n ih =>
    rw [show (27:Int)-41*↑(n+1:Nat)=27-41*↑n-41 by omega]
    exact ih.west

variable (w : Word)

theorem width : (input w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [input,ih];omega

theorem bottomRow : Lower (board w) (bottom w.length) 0 := by
  have h : Lower field (bottom w.length) 0 :=
    (lead (13*time w.length w.length+5)).phase (by omega)
  intro j
  rw [←h j]
  apply plain
  intro i hi
  have := later w.length hi
  unfold bottom point
  omega

theorem top : Top (board w) 39 11 := by
  intro i
  rw [plain _ _ (by intro j _;unfold point;omega),field,translate,
    show 39+↑i-27=(12:Int)+↑i by omega]
  exact Edge.upperSource i

def base : Clock where
  x := board w
  d := 39
  P := 2
  E := launch 0 (input w)
  B := fun j => witness (bottom w.length) 39 (2^(1+j))
  H := Top.returns (k:=0) (top w) (by decide +kernel)
  L := by
    intro j
    have h := (bottomRow w).changed 39 (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

def sender : Clock where
  x := board w
  d := 39
  P := 26
  E := launch 0 (input w)
  B := (base w).distance
  H := Top.returns (k:=0) (top w) (by decide +kernel)
  L := by
    intro j
    have p := odd (base w) j 6
    rw [Clock.row,show (base w).P=2 from rfl,←Nat.mul_assoc] at p
    exact p

theorem loaded : (sender w).Loaded prog := by
  have p : (List.ofFn fun i : Fin (Fast.raw prog).length =>
      (Ray.walk 11 25).testBit (1+i.val))=Fast.raw prog := by decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←(top w).run 25 (1+i.val)]
  change frame (board w) 25 (39+1+↑i.val)=_
  apply congrArg (frame (board w) 25)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
