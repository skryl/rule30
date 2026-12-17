import Rule30.BobbinCrossingPeriod

/-! Flipping any point up to and including the returned head reverses both the read and the later alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header input live elapsed time returnDate)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

theorem dates (b : Bool) (n : Nat) :
    Pin.time true b 1=beat 0 ∧ Pin.time true b 3=Pin.returnDate b ∧
    beat 0<Pin.returnDate b ∧ Pin.returnDate b<due n := by
  exact ⟨(Pin.timing b).1,(Pin.timing b).2.1,(Pin.timing b).2.2.1,
    by rw [(appointment n).1];unfold Pin.returnDate;split <;> omega⟩

theorem returns (n : Nat) (b : Bool) :
    moving n true b 1 pin=b ∧ moving n true b 3 pin=b := by
  constructor
  · rw [moving,now,(dates b n).1]
    exact (contacts n true b 0).2.2
  rw [moving,now,real,(dates b n).2.1,physical,
    show Pin.returnDate b=early 0+(154+rate*Pin.reduced b)+8192*(if b then 560 else 0) by
      cases b <;> decide,
    lapsAt _ _ _ _ _ _ (Int.le_refl _),Ruler.add]
  exact ((before n true b 0).run _ 0).trans (returnBit b)

theorem birth (n : Nat) (b : Bool) (j : Nat) (v : Word) :
    parse n true b 1 (now n true b 1) j v ↔ j=1 ∧ v=[b,false]++P := by
  rw [unique n _ _ (Pin.oneLive b),(Pin.firstBirth b).1,eq_comm (a:=1) (b:=j)]

theorem head (n : Nat) (b : Bool) (j : Nat) (v : Word) :
    parse n true b 3 (now n true b 3) j v ↔
      j=3 ∧ v=true::(false::false::false::false::(if b then Y else [])) := by
  rw [unique n _ _ (Pin.threeLive b),(Pin.firstBirth b).2,eq_comm (a:=3) (b:=j)]

theorem altered (n : Nat) (b : Bool) (l : s≤Pin.returnDate b) :
    let t := Pin.returnDate b
    trial n true b s t (site n t)=(!b) ∧
      ∀ j v,¬parse n true b 3 (trial n true b s t) j (true::v) := by
  have e : view n (real n true b (Pin.returnDate b)) (Pin.returnDate b)=moving n true b 3 := by
    rw [moving,now,(dates b n).2.1]
  have h := rotated (a:=true) (b:=b) (n:=n) l
  rw [e] at h
  have m := Bool.eq_not_of_ne h.1
  rw [(returns n b).2] at m
  refine ⟨m,?_⟩
  have g := Pin.date _ _ (Pin.threeLive b)
  rw [(Pin.firstBirth b).2] at g
  intro j v
  rw [parse,(dates b n).2.1]
  apply Queue.Binary.noHead (c:=clock n true b) (n:=Pin.elapsed true b 3) (j:=3)
    (v:=false::false::false::false::(if b then Y else [])) (head:=true) g
  rw [←seen,show 3+1=4 by decide,tapped]
  exact h

theorem through (n : Nat) (h : s≤Pin.returnDate true) :
    let t := Pin.returnDate true
    real n true true t (site n t)=true ∧ trial n true true s t (site n t)=false ∧
      (∀ j v,¬parse n true true 3 (trial n true true s t) j (true::v)) ∧
      (∀ k,¬alarm.fires (real n true true k)) ∧ reports (trial n true true s) (due n) := by
  obtain ⟨u,v⟩ := altered n true h
  have e := (returns n true).2
  rw [moving,now,(dates true n).2.1] at e
  exact ⟨e,u,v,quiet _,firstAfter (Nat.le_trans h (Nat.le_of_lt (dates true n).2.2.2))⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
