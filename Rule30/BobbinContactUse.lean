import Rule30.BobbinContactSimulation

/-! On 11 this moving site is an actual generated high, three places back, then the phase-four head. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

theorem dates : Pin.time true true 11=write ∧ Pin.time true true 14=read :=
  ⟨Echo.timestamp 4,Echo.timestamp 5⟩

theorem sourceEvents :
    (Pin.tape 10).head?=some true ∧ phase 10=0 ∧
    Pin.tape 11=(Pin.tape 10).tail++P ∧ Pin.tape 11=[false,false,false,true,false,false,false,false] ∧
    Pin.tape 14=P ∧ phase 14=4 ∧ Pin.tape 15=P.tail++birth 4 := by decide +kernel

theorem rawSite (n : Nat) (t : Nat) :
    bit n t=Crossing.point (delay n) t ((clock n true true).tap 15) := by
  rw [tapped,coordinate]

theorem physicalHigh (n : Nat) :
    let u := real n true true write
    let v := real n true true read
    (∀ i w,parse n true true 11 u i w ↔ i=11 ∧ w=Pin.tape 11) ∧
    (∀ i w,parse n true true 14 v i w ↔ i=14 ∧ w=P) ∧
    u (Crossing.point (delay n) write ((clock n true true).tap (11+1+3)))=false ∧
    v (Crossing.point (delay n) read ((clock n true true).tap (14+1)))=false := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro i w
    rw [←dates.1,eq_comm (a:=i) (b:=11)]
    exact unique _ _ _ (Pin.forever _) _ _
  · intro i w
    rw [←dates.2,eq_comm (a:=i) (b:=14),←sourceEvents.2.2.2.2.1]
    exact unique _ _ _ (Pin.forever _) _ _
  · rw [show 11+1+3=15 by decide,←rawSite]
    exact (pair _ _ _).1
  rw [show 14+1=15 by decide,←rawSite]
  exact (pair _ _ _).2

def flip (n t : Nat) := CyclicScan.Duet.change (real n true true t) (bit n t) true
def trial (n t : Nat) := splice n true true t (flip n t)

theorem front (n t : Nat) : Ahead n true true t (flip n t) :=
  fun _ h => CyclicScan.Duet.change.other _ _ _ (by omega)

theorem erased (n : Nat) (h : s≤read) (i : Nat) (v : Word) :
    ¬parse n true true 14 (trial n s read) i (true::v) := by
  have l := front n s
  have z := transport l h
  rw [flip,CyclicScan.Duet.change.bit] at z
  have e : Rightmost (trial n s read) (real n true true read) (bit n read) := by
    refine ⟨?_,fun j p => unchanged l _ _ p⟩
    unfold trial flip
    rw [z]
    simp
  have g := Pin.date _ _ (Pin.forever 14)
  change _=age 14 (Pin.tape 14) at g
  rw [sourceEvents.2.2.2.2.1] at g
  unfold parse
  apply Queue.Binary.noHead (c:=clock n true true) (n:=Pin.elapsed true true 14) (j:=14)
    (v:=[false,false,false,false]) (head:=true) g
  rw [←seen,moving,now,dates.2,show 14+1=15 by decide]
  rw [rawSite] at e
  exact ⟨e.1,fun _ p => e.2 _ (by unfold Crossing.point;omega)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
