import Rule30.CouplerCopyTape

/-! The two genuinely different tapes meet the same physical contact at
the same tick, with the same header and exactly the same panel geometry. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Copper
open Flag (mark carries front scan scanned)
open CTS (halted)
set_option maxRecDepth 4096

variable (n : Nat) (b : Bool)

def delay := 47*2^command n-8323
def socket : GuardFork.Socket := ⟨program,command n,delay n,0⟩

theorem bodyZeros : body (zeros n)+1=2^n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [zeros,List.replicate_succ,body,Nat.pow_succ]
    change 1+0+2*body (zeros k)+1=_
    omega

theorem bodyExtra : body (extra n)=3*2^(gap n+1) := by
  rw [extra,body,Queue.Binary.appended,show (zeros (gap n)).length=gap n by simp [zeros],
    show body [true]=2 from rfl,Nat.pow_succ,show true.toNat=1 from rfl]
  have h := bodyZeros (gap n)
  omega

theorem ageShort : age 0 (input n false)=8323 := rfl

theorem ageLong : age 0 (input n true)=8323+3*2^(command n+1) := by
  rw [input,if_pos rfl,age,Queue.Binary.appended,bodyExtra,
    show body stem=4159 from rfl,show stem.length=12 from rfl,
    show command n+1=12+(gap n+1)+1 by unfold gap command;omega,
    Nat.pow_succ _ (12+_),Nat.pow_add 2 12 (gap n+1)]
  simp only [show (2:Nat)^12=4096 from rfl, Nat.pow_zero,Nat.one_mul]
  omega

theorem common : 8323+delay n=47*2^command n := by
  have h := Nat.pow_le_pow_right (by decide:0<2) (show 19≤command n by unfold command;omega)
  unfold delay
  omega

theorem arm : (socket n).Meets (input n b) b := by
  refine ⟨alive n b _,?_⟩
  cases b
  · refine ⟨[true,true,false],?_,?_⟩
    · change (current n false (command n)).tape=_
      rw [actual];rfl
    rw [ageShort,age,show 2*body [false,true,true,false]+5=47 from rfl,Nat.mul_comm]
    exact common n
  refine ⟨[false,false,true],?_,?_⟩
  · change (current n true (command n)).tape=_
    rw [bypass];rfl
  rw [ageLong,age,show 2*body [true,false,false,true]+5=53 from rfl,Nat.pow_succ]
  change _+delay n=2^command n*53
  have := common n
  omega

def x := (socket n).encoding.row (input n b)
def time := (socket n).time (input n b)
def tick := (socket n).tick
def due := (socket n).due
def origin := (socket n).origin
def ray (i : Nat) := ((socket n).sender (input n b)).tap (i+1)
def pin (i : Nat) := ray n b i-(socket n).station+↑(time n b i)

theorem mounted : x n b=(socket n).start (input n b) := (socket n).installed _

theorem date : time n b (command n)=tick n := ((socket n).event (arm n b)).2.1

theorem sooner {i j : Nat} (h : i<j) : time n b i<time n b j :=
  (socket n).earlier _ (alive n b j) h

theorem incoming {i : Nat} (h : i<command n) : time n b i<tick n := by
  rw [←date n b]
  exact sooner n b h

end Rule30.Coupler.Copy
