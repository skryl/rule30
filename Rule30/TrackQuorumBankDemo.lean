import Rule30.TrackQuorumBankMaster

/-! A small physical replay of the same pilot and live meter.
The first production in this one-rule Queue is 00, so the boot
coefficient is 36 in place of the universal table's 39268272548. -/
namespace Rule30.TrackQuorum.Bank.Demo
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def due (p : CTS.Program) (k : Nat) :=
  period p*(1+8^k*Queue.body (Queue.production p (3*0) true))

def fire (p : CTS.Program) (f : Stream) (t : Nat) :=
  (List.range t).any (fun k =>
    let b := due p k
    decide (b≤t) && first p f k && bell p (iterate p f b (t-b))) && marker p f t

theorem shape (P : Word) (f : Stream) (t : Nat) :
    fire (Shape.table P) f t=direct (Shape.table P) f t := by
  simp only [fire,due,Clock.initialBody,direct,hit,Clock.boot]

def table : CTS.Program := ⟨1,by decide,fun _ => [false,false]⟩
def word : Word := [true]
def stream := trace table word

theorem cadence : period table=512 := by
  change HeadBoundary.power ((Queue.data table).length+2)*2^4=512
  have a : Queue.width table=5 := by
    change max (Nat.log2 18) 0+1=5
    simp [Nat.log2]
  rw [Queue.length,a]
  rfl

theorem constants :
    period table=512 ∧ Queue.stamp table word=3585 ∧ due table 1=147968 ∧
    date table 0=4096 ∧ date table 1=32768 := by
  rw [Queue.stamp,←period,due,date,date,cadence]
  decide +kernel

theorem pilot :
    query table stream 0=false ∧ estimate table stream 1=7 ∧ query table stream 1=true ∧
    period table*7+1+date table 1=36353 := by
  have a : word.length=1 := rfl
  rw [stream,Bool.eq_false_iff,Ne,recognized,recognized,
    Bank.measured table (show word.length≤1 by omega)]
  exact ⟨by omega,rfl,by omega,by rw [constants.1,constants.2.2.2.2]⟩

theorem openingOne : opening table word 1 (due table 1) := by
  have a : opening table word 0 0 := .start
  have u := Clock.advance a (v:=[]) (a:=true) rfl
  simp only [Nat.zero_add] at u
  exact u

theorem bound : Probe.extent table word<due table 1 := by
  rw [Probe.extent,constants.2.1,constants.2.2.1];decide

theorem terminal :
    Probe.ring table (Probe.trace table word) (due table 1) (258560-due table 1) ∧
    opening table word 3 258560 ∧ line table word 3=[] := by
  have r := Probe.beginRun openingOne (show Empty.expanded table word 1 from (by decide : 1<1+2))
  have z : word≠[] := by decide
  have g := Probe.advance (Nat.le_of_lt bound) z r
    (show line table word 1=false::[false] from rfl)
  have h := Probe.advance (Nat.le_of_lt bound) z g
    (show line table word 2=false::[] from rfl)
  have e : line table word 3=[] := rfl
  obtain ⟨n,o,d⟩ := Probe.endAt (Nat.le_of_lt bound) h e
  have t := (TrackLyric.West.measured o).1
  rw [constants.2.1,constants.1,e,scale,Queue.body] at t
  have l : due table 1+n=258560 := by omega
  rw [l] at o
  exact ⟨by rw [show 258560-due table 1=n by omega];exact d,o,e⟩

theorem exact (t : Nat) : fire table stream t=true ↔ t=258560 := by
  have q : restore table (trace table word)=Probe.trace table word := pair ..
  simp only [fire,Bool.and_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq,
    stream,firstHit,show word.length=1 by rfl,listen,ring,q]
  constructor
  · rintro ⟨⟨k,_,⟨l,rfl⟩,g⟩,_⟩
    have a := Probe.single g terminal.1
    have := constants.2.2.1
    omega
  rintro rfl
  refine ⟨⟨1,by decide,⟨by rw [constants.2.2.1];decide,rfl⟩,terminal.1⟩,?_⟩
  rw [marker,q]
  exact atEdge (Probe.edge table word) (by have := bound;rw [constants.2.2.1] at this;omega)
    (by decide) (by unfold Probe.extent;omega)

end Rule30.TrackQuorum.Bank.Demo
