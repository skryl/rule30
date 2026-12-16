import Rule30.CopperGuardBatchSocket

/-!
The real pair executes one common program at a shared strobe.
The panel meets each active run inside the first third of a
genuine leading-zero pop. Every quiet run passed K earlier.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardFork (Socket)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)

open Queue.Binary (State Move parse)

def board (s n j : Nat) (b : Bool) := sender s n (input s n j b)
def stamp (s n j : Nat) (b : Bool) := Queue.Binary.elapsed program (input s n j b)
def tick (s n j : Nat) (b : Bool) (i : Nat) := stride s n*stamp s n j b i
def reads (s n j : Nat) (b : Bool) (i : Nat) (w : Word) :=
  parse (board s n j b) (socket s n).width
    ((board s n j b).row (stamp s n j b i)) i w=true

variable (s n j : Nat) (h : j≤s) (b : Bool) (i : Nat)

include h

theorem advance :
    let c := board s n j b
    let t := stamp s n j b i
    let z := current s n j b i
    State c z t ∧ reads s n j b i z.tape ∧
      ∃ k, 0<k ∧ (∀ d, Move c (Queue.Fast.shape program) (c.row t) d ↔ d=k) ∧
        t+k=stamp s n j b (i+1) ∧ State c (CTS.next z) (t+k) :=
  Queue.Binary.move (loaded s n (input s n j b)) rfl (livePair s n j h b (i+1))

theorem earlier {i k : Nat} (l : i<k) : tick s n j b i<tick s n j b k :=
  Nat.mul_lt_mul_of_pos_left
    (Queue.Binary.earlier (loaded s n (input s n j b)) rfl (livePair s n j h b k) l)
    (positive s n)

theorem absolute : age 0 (input s n j b)+stamp s n j b i=age i (current s n j b i).tape :=
  (Queue.Binary.reaches (c:=board s n j b) rfl (livePair s n j h b i)).2.1

theorem ageK : origin s n j+stamp s n j false (rank s n)=loadAge s n := by
  have e := absolute s n j h false (rank s n)
  rw [ready _ _ _ h] at e
  exact e

theorem launch : stamp s n j false (rank s n)+gap s n j=target s n := by
  have a := originLe s n j h
  have e := ageK s n j h
  unfold target gap
  omega

theorem offset : tick s n j false (rank s n)+stride s n*gap s n j=(socket s n).tick := by
  rw [tick,←Nat.mul_add,launch s n j h,date]

theorem quietEarlier : tick s n j true (rank s n)<tick s n j false (rank s n) := by
  have a := absolute s n j h true (rank s n)
  have q := absolute s n j h false (rank s n)
  rw [gapPair _ _ _ h,quietLoad _ _ _ h] at a
  rw [ready _ _ _ h] at q
  have e : age (rank s n) (Siren.render (trainOut j)) < loadAge s n := by
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
    have z : (Siren.render (trainOut j)).length<(Siren.render (Siren.train (volume s n))).length := by
      rw [Siren.lengthTrain,Siren.length,trainOut,Siren.plain,List.length_map,copies,
        show wordOut.length=3 from rfl]
      have := (timing s n j h).2.2.1
      omega
    have := longer _ _ z
    omega
  change origin s n j+_+stamp s n j true (rank s n)=
    age (rank s n) (Siren.render (trainOut j)) at a
  change origin s n j+stamp s n j false (rank s n)=loadAge s n at q
  rw [tick,tick]
  apply Nat.mul_lt_mul_of_pos_left _ (positive s n)
  have := Nat.two_pow_pos (rank s n)
  omega

theorem pop : stamp s n j false (rank s n+1)=
    stamp s n j false (rank s n)+2^rank s n*3 := by
  let k := rank s n
  let w := true::true::false::Siren.render (Siren.train (volume s n-1))
  have e : (current s n j false k).tape=false::w := by
    rw [show k=rank s n from rfl,ready _ _ _ h]
    change Siren.render (Siren.train (volume s n))=_
    rw [show volume s n=volume s n-1+1 by unfold volume;omega,Siren.more]
    rfl
  have a := absolute s n j h false k
  have q := absolute s n j h false (k+1)
  rw [e] at a
  have f : (current s n j false (k+1)).tape=w := by
    rw [current,successor]
    have v (x : CTS.Config program) (m : x.tape=false::w) : (CTS.next x).tape=w := by
      cases x with
      | mk _ y =>
        change y=false::w at m
        subst y
        rfl
    exact v _ e
  rw [f] at q
  have d : age k (false::w)+2^k*3=age (k+1) w := by
    rw [age,body,Bool.toNat_false,age,←Nat.mul_add,Nat.pow_succ,Nat.mul_assoc]
    congr 1;omega
  change stamp s n j false (k+1)=stamp s n j false k+2^k*3
  omega

theorem during :
    tick s n j false (rank s n)≤(socket s n).tick ∧
    (socket s n).tick<tick s n j false (rank s n)+stride s n*2^rank s n ∧
    (socket s n).tick<tick s n j false (rank s n+1) := by
  have d : gap s n j<2^rank s n := by
    have := originLt s n j h;unfold gap;omega
  have u := Nat.mul_lt_mul_of_pos_left d (positive s n)
  rw [←offset s n j h,tick,tick,pop s n j h,Nat.mul_add,←Nat.mul_assoc]
  omega

end Rule30.Copper.GuardBatch
