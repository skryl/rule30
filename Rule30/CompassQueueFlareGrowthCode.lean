import Rule30.CompassQueueFlareGrowthLive

/-! A closed integer expression for the chosen launch. The
command count is the same for the two input tapes. The physical
duration and patch width use the distinguishing input bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
open Pulse (Word)

def index (w : Word) := (w.length/4-1).log2
def sign (w : Word) := (w.reverse[2]?).getD false
def stages (d : Nat) := 6*3^(d+1)+4*d+5-4*2^(d+1)
def series (n : Nat) := (38*64^n-38)/63
def weight (d : Nat) (b : Bool) :=
  if b then 295+512*series (3*(active d/2+1))
  else 5+8*series (3*2^d+((stages d-3)/4-(2^d+1))+1)

def countAt (w : Word) := stages (index w)
def wait (w : Word) :=
  2^(3*countAt w)*weight (index w) (sign w)-launch 0 w

def code := Focus.Path.code program countAt wait

theorem recovered (d : Nat) (b : Bool) :
    index (input d b)=d ∧ sign (input d b)=b := by
  constructor
  · rw [index,input,length,show (4*2^d+4)/4-1=2^d by omega,Nat.log2_two_pow]
  rw [sign,input,tape,List.reverse_append,List.getElem?_append_left (by simp [flag])]
  rfl

theorem number (d : Nat) : stages d=steps d := by
  rw [stages,←formula];omega

theorem requested (d : Nat) (b : Bool) : countAt (input d b)=steps d := by
  rw [countAt,(recovered d b).1,number]

theorem radix (n : Nat) : body (pairs n)=series n := by
  have z (m : Nat) : 63*body (pairs m)+38=38*64^m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pairs,body,body,Nat.pow_succ]
      simp [Bool.toNat]
      omega
  have q := z n
  unfold series
  omega

theorem packed (d : Nat) (b : Bool) : weight d b=body (finished d b)+1 := by
  cases b
  · rw [weight,if_neg (by decide),number,steps,show (4*rounds d+3-3)/4=rounds d by omega,
      finished,if_neg (by decide),unmarked,extra,body,radix]
    simp [Bool.toNat];omega
  rw [weight,if_pos rfl,finished,if_pos rfl,reported,body,body,body,radix]
  simp [Bool.toNat];omega

theorem calibrated (d : Nat) (b : Bool) :
    Focus.Path.elapsed program (input d b) (steps d)=wait (input d b) := by
  have e : Focus.Path.state program (input d b) (steps d)=terminal (finished d b) :=
    (route d b).1
  rw [Focus.Path.elapsed,e,Queue.formula,wait,requested,(recovered d b).1,
    (recovered d b).2,packed]
  rfl

def time (d : Nat) (b : Bool) := Focus.Path.duration program (wait (input d b))
def place (d : Nat) (b : Bool) := Focus.Path.cell program (wait (input d b))
def clock (d : Nat) (b : Bool) :=
  Focus.Path.reader program (input d b) (steps d) (wait (input d b))

theorem installed (d : Nat) (b : Bool) :
    code.row (input d b)=(clock d b).x := by
  rw [code,Focus.Path.encoded,requested]
  rfl

theorem period : (Focus.Path.seed program).P=1024 := rfl

theorem trueTime (d : Nat) (b : Bool) : time d b=1024*wait (input d b) := by
  rw [time,Focus.Path.duration,period]

theorem moving (d : Nat) (b : Bool) :
    (clock d b).Loaded program ∧
    (clock d b).tap (3*steps d+1)+↑(time d b)=place d b :=
  ⟨Focus.Path.loaded ..,Focus.Path.position ..⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
