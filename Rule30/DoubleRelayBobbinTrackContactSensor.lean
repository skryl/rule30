import Rule30.DoubleRelayBobbinTrackContactSingle

/-! A nine-sample moving sensor for the singleton sweep. Both the
opening and the comparisons refer only to the physical row, its fixed
header length, the ordinal n and the elapsed time t. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Contact
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Weave (Machine State program start slot clock cost)
set_option Elab.async false

def sensor (d : Nat) (x : Row) (n t : Nat) :=
  n%8=0 ∧ Open 8 d x n t ∧ Retry.inspect x (tests d x n t (Weave.input [false]))=true

theorem nine (d : Nat) (x : Row) (n t : Nat) :
    (tests d x n t (Weave.input [false])).length=9 :=
  total ..

def row (m : Machine) (w : Word) :=
  (Queue.code (program m.compile)).row (Weave.input w)

def width (m : Machine) := (Queue.data (program m.compile)).length

variable (m : Machine) (w : Word)
local notation "P" => program m.compile
local notation "Q" => Queue.panel P
local notation "S" => (false,w)

theorem sensorDate (n : Nat) :
    (∃t,sensor (width m) (row m w) n t) ↔
    ∃i,n=clock m.compile S i ∧ m.state S i=(false,[false]) := by
  rw [←at_date]
  have z := matchWord_iff (p:=P) (w:=Weave.input w) (n:=n) (Weave.input [false]) (by decide)
  constructor
  · rintro ⟨t,a,o,g⟩
    exact ⟨a,z.mp ⟨t,o,g⟩⟩
  rintro ⟨a,h⟩
  obtain ⟨t,o,g⟩ := z.mpr h
  exact ⟨t,a,o,g⟩

theorem geometry {n t : Nat} (h : sensor (width m) (row m w) n t) :
    n≤t ∧ t+(Q).P*Queue.launch 0 (Weave.input w) = (Q).P*(2^(3*n)*9586983) := by
  obtain ⟨_,o,g⟩ := h
  change Open (P).size (Queue.data P).length
    ((Queue.code P).row (Weave.input w)) n t at o
  have e := o.full.2.2.2
  rw [(o.inspect _).mp g,Queue.formula (3*n),show
    Queue.body (Weave.input [false])+1=9586983 by decide] at e
  exact ⟨o.long,e⟩

theorem precisely (n t : Nat) :
    sensor (width m) (row m w) n t ↔
    (∃i,n=clock m.compile S i ∧ m.state S i=(false,[false])) ∧
    t+(Q).P*Queue.launch 0 (Weave.input w) = (Q).P*(2^(3*n)*9586983) := by
  constructor
  · exact fun h => ⟨(sensorDate m w n).mp ⟨t,h⟩,(geometry m w h).2⟩
  rintro ⟨g,e⟩
  obtain ⟨u,h⟩ := (sensorDate m w n).mpr g
  have : t=u := Nat.add_right_cancel (e.trans (geometry m w h).2.symm)
  subst t
  exact h

theorem registered :
    (∃n t,sensor (width m) (row m w) n t) ↔
    ∃i,m.state S i=(false,[false]) := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨i,_,g⟩ := (sensorDate m w n).mp h
    exact ⟨i,g⟩
  rintro ⟨i,g⟩
  exact ⟨_,(sensorDate m w _).mpr ⟨i,rfl,g⟩⟩

theorem forever (g : ∀k,∃i,k≤i ∧ m.state S i=(false,[false])) (k : Nat) :
    ∃n t,k≤n ∧ n≤t ∧ sensor (width m) (row m w) n t := by
  obtain ⟨i,l,h⟩ := g k
  obtain ⟨t,a⟩ := (sensorDate m w _).mpr ⟨i,rfl,h⟩
  exact ⟨_,_,Nat.le_trans l (long_enough m S i (by rw [h];decide)),(geometry m w a).1,a⟩

end Rule30.DoubleRelay.Bobbin.Track.Contact
