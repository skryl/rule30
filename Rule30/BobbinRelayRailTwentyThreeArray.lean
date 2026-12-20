import Rule30.BobbinRelayRailTwentyThree
import Rule30.BobbinRelayRailTwinMove

/-!
A 299-cell repeating eastern background and two 372-cell memory
words. All three present the same clock to the next piece on every
tick. After 23 ticks the background is unchanged and both memory
words have switched, in the frame moving one site right per tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
open Fifteen.Branch.Pick.Short
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

def base : Nat := 0x69bd30ea4f553aabd63a614c3e56d2ab9554c7987ad026a8b559aab0f21e98bf855e2aa1563
def tile (b : Bool) : Nat := if b then
  0xd37a61d49eaa7557ac74c2987cada5572b1feb0a19fac6e4f09f551471694c445ffecd79b6906fa8e16d190e3f9d6 else
  0xd37a61d49eaa7557ac74c2987cada5572aa9fb419c1689dc01db80bdf3b06459357d767bf31563181fc4c215a8326
def clock := (digits "00212121212121212121202").reverse

def western (x : Row) (p : Int) : Tape := fun i => x (p-1-↑i)
def level (x : Row) (p : Int) := Growth.triple (x (p+1)) (x p)
def Block (x : Row) (p : Int) (l w : Nat) := ∀i<l,western x p i=w.testBit i

variable {x : Row} {p : Int} {l w i : Nat} {q : Carry}

theorem evolve (x : Row) (p : Int) :
    western (Rule30.step x) (p+1)=fill (level x p) (western x p) := by
  funext i
  have b : (level x p).bit=x p := by
    unfold level Growth.triple
    cases x p <;> cases x (p+1) <;> rfl
  have a : (level x p).opened=(x p || x (p+1)) := by
    unfold level Growth.triple
    cases x p <;> cases x (p+1) <;> rfl
  match i with
  | 0 => simp only [western,Rule30.step,localRule,fill,a,Int.natCast_zero,Int.sub_zero,Int.add_sub_cancel]
  | 1 =>
    rw [fill,b]
    simp only [western,Rule30.step,localRule,Int.natCast_zero,Int.natCast_one,Int.sub_zero,Int.add_sub_cancel]
    rw [show p-1+1=p by omega]
  | i+2 =>
    rw [fill,push]
    simp only [western,Rule30.step,localRule,Int.natCast_add,show ((2:Nat):Int)=2 by rfl,Int.natCast_one,Int.add_sub_cancel]
    rw [show p-(↑i+2)-1=p-1-(↑i+2) by omega,
        show p-(↑i+2)+1=p-1-↑i by omega,show p-(↑i+2)=p-1-(↑i+1) by omega]

theorem Block.tick (h : Block x p l w) (a : level x p=q) :
    Block (Rule30.step x) (p+1) l (Repeat.nextBits q w) := by
  intro j hj
  rw [evolve,a,←Repeat.next_ok]
  exact fillLocal h q j hj

theorem Block.sends (h : Block x (p+↑(l+2:Nat)) (l+2) w) :
    level x p=Twin.readEnd l w := by
  have a := h l (by omega)
  have b := h (l+1) (by omega)
  rw [western,show p+↑(l+2:Nat)-1-↑l=p+1 by omega] at a
  rw [western,show p+↑(l+2:Nat)-1-↑(l+1:Nat)=p by omega] at b
  rw [level,a,b];rfl

def check (l : Nat) : Trace → Nat → Nat → Bool
  | [],w,z => w%2^(l+2)==z
  | a::t,w,z => Twin.readEnd l w == a && check l t (Repeat.nextBits a w) z

theorem clocked : check 297 clock base base=true := by decide +kernel
theorem flips (b : Bool) : check 370 clock (tile b) (tile (!b))=true := by
  cases b <;> decide +kernel

theorem pin (b : Bool) : (tile b).testBit 4=b := by cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
