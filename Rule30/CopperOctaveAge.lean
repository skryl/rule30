import Rule30.CopperOctaveSignature

/-! Changing the middle selected symbol from X0 to X1 changes the initial age by exactly one dyadic stride. All other source cells are arbitrary within the five tiles. -/
namespace Rule30.Copper.Octave
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

theorem difference (u v : Word) :
    age 0 (Weave.input (u++true::v))=
      age 0 (Weave.input (u++false::v))+2^(8*u.length+1) := by
  have split (b : Bool) : Weave.input (u++b::v)=
      Weave.input u++(Weave.letter b++Weave.input v) := by
    simp only [Weave.input,List.flatMap_append,List.flatMap_cons]
  have a : body (Weave.letter true++Weave.input v)=body (Weave.letter false++Weave.input v)+1 := by
    rw [Queue.Binary.appended,Queue.Binary.appended]
    change 257+2^8*body (Weave.input v)=256+2^8*body (Weave.input v)+1
    omega
  rw [split,split,age,age,Queue.Binary.appended (Weave.input u),Queue.Binary.appended (Weave.input u),a,
    Weave.length,Nat.pow_succ,Nat.mul_add (2^(8*u.length)),Nat.mul_one]
  omega

def left {h : Nat} (z : Fill h) := tile z 0 false ++ tile z 1 false
def right {h : Nat} (z : Fill h) :=
  List.ofFn (z 2) ++ (tile z 3 false ++ tile z 4 false)
def span (h : Nat) := 2^K h
def gap (h : Nat) := 2^rank h
def first {h : Nat} (z : Fill h) (b : Bool) := span h*begin b-age 0 (tape z b)
def nextAt {h : Nat} (z : Fill h) (b : Bool) := span h*finish b-age 0 (tape z b)

variable {h : Nat} (z : Fill h)

theorem split (b : Bool) : word z b=left z++b::right z := by
  unfold word left right tile
  simp only [List.append_assoc,List.cons_append]

theorem shift : age 0 (tape z true)=age 0 (tape z false)+gap h := by
  rw [tape,tape,split,split,difference,left,List.length_append,term,term,
    show 8*(R h+R h)+1=rank h by unfold rank;omega]
  rfl

theorem room (h : Nat) : 40*R h+5≤K h := by
  have := positive h
  unfold K preludeCount;omega

theorem big (h : Nat) : 1024≤span h := by
  have a := positive h
  have b := room h
  exact Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show 10≤K h by omega)

theorem narrow (b : Bool) : age 0 (tape z b)<span h := by
  let u := tape z b
  have g := (Queue.Binary.bounds u).2
  have v : u.length+1+2≤K h := by
    rw [show u.length=40*R h from full z b]
    have := room h
    omega
  have d := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) v
  rw [Nat.pow_add,show 2^2=4 from rfl] at d
  have := Nat.two_pow_pos (u.length+1)
  rw [age,Nat.pow_zero,Nat.one_mul,span]
  change 2*body u+5<2^K h
  omega

theorem aligned (b : Bool) :
    age 0 (tape z b)+first z b=age (K h) (now z b (K h)).tape := by
  have y := narrow z b
  have d : now z b (K h)=target b 0 := arrival z b 0
  have w : 2*body (target b 0).tape+5=begin b := by
    have f := (clockData b).1
    rw [weight,Nat.pow_zero,Nat.one_mul] at f
    exact f
  conv => rhs;rw [d,age,w,←show span h=2^K h from rfl]
  rw [first,Nat.add_sub_of_le]
  exact Nat.le_trans (Nat.le_of_lt y) (Nat.le_mul_of_pos_right _ (by cases b <;> decide))

theorem elapsed0 (b : Bool) : Queue.Binary.elapsed p (tape z b) (K h)=first z b := by
  change age (K h) (now z b (K h)).tape-age 0 (tape z b)=_
  rw [←aligned,Nat.add_sub_cancel_left]

theorem elapsed1 (b : Bool) : Queue.Binary.elapsed p (tape z b) (K h+1)=nextAt z b := by
  change age (K h+1) (now z b (K h+1)).tape-age 0 (tape z b)=_
  rw [arrival,age,Nat.pow_add,Nat.mul_assoc,nextAt,←(clockData b).2]
  rfl

end Rule30.Copper.Octave
