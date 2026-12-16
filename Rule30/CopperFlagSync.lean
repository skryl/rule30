import Rule30.CopperFlagClock

/-! The common stride lands on the prepared strip. Site 31 is exactly
the moving head tap on both generated tapes. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Loop (Setup)
open Queue.Binary (parse Move)
set_option maxRecDepth 4096
def scale (n : Nat) := Duo.calibrate (odd n) (700+count n)
def setup (n : Nat) : Setup := ⟨count n,(scale n).w,(scale n).positive⟩
def stride (n : Nat) := 128*(scale n).P
def sender (n : Nat) (b : Bool) :=
  board (setup n) b (scale n).odd (age 0 (input n b))
def travel (n : Nat) := stride n*epoch n

variable (n : Nat) (b : Bool)

theorem positive : 0<stride n := by
  have := (scale n).odd
  unfold stride;omega

set_option exponentiation.threshold 1024 in
theorem sync : 128+travel n=span (setup n) := by
  have h := (scale n).law
  rw [show 700+count n+1=rank (count n)+700 by unfold rank;omega,Nat.pow_add] at h
  change 128+128*(scale n).P*epoch n=128*2^rank (count n)*2^700*(scale n).w
  rw [Nat.mul_assoc,Nat.add_comm]
  rw [←Nat.mul_succ,Nat.succ_eq_add_one,h]
  simp only [Nat.mul_assoc]

theorem timing : 128+stride n*strobe n b (count n)=span (setup n) := by
  rw [common];exact sync n

theorem address : (sender n b).tap (count n+1)+↑(travel n)=31 := by
  have h : (sender n b).tap (count n+1)=pin (setup n)+128 :=
    tap (setup n) b (scale n).odd _
  rw [h,pin,←sync];omega

private theorem actual (q : Setup) {p : Nat} (g : p%2=1) (e t : Nat) (i : Int) :
    (board q b g e).row t i=run (start q b) (128+128*p*t) (i+↑(128*p*t)) := by
  rw [run_add];rfl

theorem readAt (i : Int) :
    (sender n b).row (epoch n) i=
      run (start (setup n) b) (span (setup n)) (i+↑(travel n)) := by
  rw [sender,actual,←sync,travel,stride]

theorem tapValue :
    let c := sender n b
    let d := c.tap (count n+1)
    d+↑(travel n)=31 ∧ c.row (epoch n) d=b := by
  dsimp only
  refine ⟨address n b,?_⟩
  rw [readAt,address,received]

theorem erased (k : Nat) (w : Word) :
    let x := trial (setup n) b
    ¬parse (sender n b) 18 (fun j => x (j+↑(travel n))) k (b::w)=true := by
  have e : (sender n b).E+epoch n=age (count n) (b::true::true::false::data n) := rawAge n b
  have h := address n b
  dsimp only
  apply Queue.Binary.noHead e
  constructor
  · dsimp only
    rw [h,trial,switched,if_pos rfl,(tapValue n b).2,received]
    cases b <;> decide
  intro i l
  dsimp only
  rw [readAt,trial,switched,if_neg (by omega)]

end Rule30.Copper.Flag
