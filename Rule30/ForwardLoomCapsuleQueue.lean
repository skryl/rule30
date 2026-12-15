import Rule30.ForwardLoomCapsule
import Rule30.CompassTriadFinite

/-! An ordinary raw Queue clock for the entire trajectory.
The initial age is the launch age of the literal singleton.
The changing tap witness uses only the unmodified western wall. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Tower.Sentry.Canal (witness)

def packet : Word := [true,true]
def program : CTS.Program := ⟨1,by decide,fun _ => packet⟩
def source (v : Bool) := CTS.initial program [v]

variable (n : Nat) (v : Bool)

def reader : Clock where
  x := board n v
  d := base n+34
  P := 2
  E := launch 0 [v]
  H := (upper n v).returns (k:=34) (P:=2) (by cases v <;> decide +kernel)
  B j := witness (origin n) (base n+34) (2^(1+j))
  L j := by
    have h := (lower n v).changed (base n+34) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : (reader n v).Loaded program := by
  change [frame (board n v) 1 (base n+34+1+↑(0:Nat)),
    frame (board n v) 1 (base n+34+1+↑(1:Nat))]=[true,true]
  rw [show base n+34+1+↑(0:Nat)=base n+↑(35:Nat) by omega,
    show base n+34+1+↑(1:Nat)=base n+↑(36:Nat) by omega,
    (upper n v).run,(upper n v).run]
  cases v <;> decide +kernel

theorem literal : run (board n v) 1 (firstRule n)=true ∧
    run (board n v) 1 (nextRule n)=true := by
  have f := loaded n v
  change [run (board n v) 1 (base n+34+1+↑(0:Nat)+↑(1:Nat)),
    run (board n v) 1 (base n+34+1+↑(1:Nat)+↑(1:Nat))]=[true,true] at f
  rw [show base n+34+1+↑(0:Nat)+↑(1:Nat)=firstRule n by unfold firstRule;omega,
    show base n+34+1+↑(1:Nat)+↑(1:Nat)=nextRule n by unfold nextRule;omega] at f
  exact ⟨(List.cons.inj f).1,(List.cons.inj (List.cons.inj f).2).1⟩

theorem tap1 : (reader n v).tap 1=parent n := by
  unfold parent
  apply (reader n v).locate ((upper n v).higher 32)
  rw [show (reader n v).P=2 from rfl]
  cases v <;> decide +kernel

theorem tap4 : (reader n true).tap 4=base n+25 := by
  apply (reader n true).locate ((upper n true).higher 25)
  rw [show (reader n true).P=2 from rfl]
  decide +kernel

theorem tap7 : (reader n true).tap 7=base n+20 := by
  apply (reader n true).locate ((upper n true).higher 20)
  rw [show (reader n true).P=2 from rfl]
  decide +kernel

theorem aligned :
    (reader n true).tap 7+↑(866:Nat)=face n ∧
    (reader n true).tap 4+↑(866:Nat)=face n+5 := by
  rw [tap4,tap7]
  unfold base face pin
  omega

def duration (a : Bool) := if a then 433 else 3

theorem command (t : Nat) :
    (reader n v).RawMove (Fast.shape program) (board n v) t ↔ t=duration v := by
  have e : (reader n v).E+0=launch 0 [v] := rfl
  rw [show board n v=(reader n v).row 0 from (Clock.zero (reader n v)).symm,
    (reader n v).rawMove (loaded n v) e]
  cases v <;> rfl

theorem successor (k : Nat) (w : Word) :
    (reader n v).parse (frame (board n v) (2*duration v)) k w=true ↔
    k=3 ∧ w=if v then packet else [] := by
  have e : (reader n v).E+duration v=launch 3 (if v then packet else []) := by
    cases v <;> rfl
  exact (reader n v).parsed e k w

theorem firstAppend (t : Nat) (q : t≤433) :
    (reader n true).parse (frame (board n true) (2*t)) 3 packet=true ↔ t=433 := by
  change (reader n true).parse ((reader n true).row t) 3 packet=true ↔ _
  rw [Clock.parse,Clock.test]
  change (7+t)%4096=440%4096 ↔ _
  omega

theorem empty :
    (reader n false).parse ((reader n false).row 3) 3 []=true ∧
    (∀t,¬(reader n false).RawMove (Fast.shape program) ((reader n false).row 3) t) := by
  refine ⟨(successor n false _ _).mpr ⟨rfl,rfl⟩,?_⟩
  rintro t ⟨j,b,w,z,_⟩
  have := ((successor n false _ _).mp z).2
  contradiction

theorem falseEcho : (reader n false).parse ((reader n false).row 435) 3 packet=true :=
  ((reader n false).parsed (n:=435) (j:=3) (u:=packet) rfl _ _).mpr ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Capsule
