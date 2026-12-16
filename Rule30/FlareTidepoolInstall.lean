import Rule30.FlareTidepoolPast

/-! Each receiver can be prepared once for all inputs. Only raw
input cells are placed after the fixed prefix. Neither timing nor
preparation uses the evolving eastern row, its length or its output. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a i : Int} {b : Bool} {t u n m k : Nat}

def input (x : Row) : Row := fun i =>
  if i<0 then bit (135+i)
  else if i<8 then (26:Nat).testBit i.toNat
  else x (i-8)

def sample (x : Row) (t : Nat) := run (input x) t 6

theorem pool (x : Row) : Pool (input x) := by
  constructor
  · intro i h
    rw [input,if_pos h,Int.sub_zero]
  rw [wrd,wrd,wrd,wrd,wrd,wrd,wrd,wrd,wrd]
  simp [input]
  <;> decide

theorem shared (x y : Row) (l : Opens t) :
    Pin.past (Pin.sender (input x) t 6) t (Pin.place t)=
    Pin.past (Pin.sender (input y) t 6) t (Pin.place t) := by
  funext j
  dsimp only [Pin.past,Beam.past,Pin.sender]
  rw [Beam.translate,Beam.translate,Beam.translate,Beam.translate]
  have g := past (pool x) (pool y) l j.val j.isLt
  exact Prod.ext (g _ (by unfold Pin.shift;omega)) (g _ (by unfold Pin.shift;omega))

def blank : Row := fun _ => false
def receiver (t : Nat) := Pin.connect (input blank) t 6
def start (t : Nat) := Pin.place t+2
def install (t : Nat) (x : Row) : Row := fun i =>
  if i<start t then receiver t i else x (i-start t)

theorem literal (t : Nat) (x : Row) (i : Int) (g : 0≤i) :
    install t x (start t+i)=x i := by
  rw [install,if_neg (by omega),show start t+i-start t=i by omega]

theorem common (t : Nat) (x y : Row) (i : Int) (g : i<start t) :
    install t x i=install t y i := by rw [install,install,if_pos g,if_pos g]

theorem constructed (x : Row) (l : Opens t) :
    install t x=Pin.connect (input x) t 6 := by
  funext i
  rw [install,receiver,Pin.connect,Pin.connect,Pin.install,Pin.install,shared x blank l]
  unfold start
  by_cases e : i<Pin.place t-↑t
  · rw [if_pos e,if_pos e,if_pos (by omega)]
  rw [if_neg e,if_neg e,Pin.sender,Pin.sender,Beam.east,Beam.east,input,input]
  split
  · simp only [if_pos (by unfold Pin.shift;omega : i-Pin.shift t 6<8)]
  · rw [if_neg (by unfold Pin.shift;omega),if_neg (by unfold Pin.shift;omega),
      show i-Pin.shift t 6-8=i-(Pin.place t+2) by unfold Pin.shift;omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
