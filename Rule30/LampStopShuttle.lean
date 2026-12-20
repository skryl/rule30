import Rule30.TrackSpoolSingle

/-!
An equal-width high-entropy source on the eight-appendant Track table.
Each independently variable slot has exactly one writable position.
Its three-epoch phase decides actual tape exhaustion on every input.
-/
namespace Rule30.LampStop.Shuttle
open TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 220000

def ticket (b : Bool) : Word := [false,false,false,false,false,false,false,b]
def stream (bs : Word) := true::true::bs.flatMap (fun b => [true,b])
def amount (bs : Word) := 2+bs.length+bs.count true
def source (bs : Word) : Window.Config := ⟨Weave.slot true,(stream bs).flatMap ticket⟩

theorem count (bs : Word) : (stream bs).count true=amount bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [stream,amount,List.count_cons] at * <;> omega

theorem length (bs : Word) : (stream bs).length=2*(bs.length+1) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [stream] at *;omega

theorem span (w : Word) : (w.flatMap ticket).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih,
      show (ticket b).length=8 from rfl]
    omega

theorem fixed (bs : Word) : (source bs).tape.length=16*(bs.length+1) := by
  rw [source,span,length];omega

theorem total (bs : Word) : amount bs=bs.count false+2*(bs.count true+1) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [amount,List.count_cons] at * <;> omega

theorem emit (w : Word) :
    Code.emit (p:=Weave.program table) (Weave.slot true) (w.flatMap ticket)=
      Weave.input (Lanes.ones (w.count true)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,Eight.emit.append,show (ticket b).length=8*1 from rfl,Weave.fixed,ih]
    cases b
    · rw [List.count_cons_of_ne (by decide : false≠true)]
      rfl
    rw [List.count_cons_self]
    rfl

theorem first (bs : Word) :
    Code.epoch (source bs) 1=Weave.start table (true,Lanes.ones (amount bs)) := by
  simp only [Code.epoch,Code.pass,Code.rear,source]
  rw [span,Weave.fixed,emit,count]
  rfl

theorem second (bs : Word) :
    Code.epoch (source bs) 2=Weave.pivot table true
      ((Lanes.ones (amount bs)).flatMap (table.write true)) := by
  rw [Code.epoch,first,Weave.first]

theorem pairs (n : Nat) : machine.walk true true (Lanes.ones n)=
    (decide (n%2=0),letters (n/2*2)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      rw [show Lanes.ones (n+2)=[true,true]++Lanes.ones n from rfl,Weave.Machine.append,
        show machine.walk true true [true,true]=(true,payload) from rfl]
      dsimp only
      rw [ih n (by omega),show (n+2)%2=n%2 by omega,show (n+2)/2*2=n/2*2+2 by omega]
      rfl

theorem third (bs : Word) :
    Code.epoch (source bs) 3=Weave.start table
      (decide (bs.count false%2=0),letters (amount bs/2*2)) := by
  rw [Code.epoch,second,Weave.second]
  change Weave.start table (Weave.turn machine.compile (true,Lanes.ones (amount bs)))=_
  rw [Weave.Machine.exactly,Weave.Machine.turn,pairs,
    show amount bs%2=bs.count false%2 by have := total bs;omega]

theorem transfer (c : Window.Config) (k : Nat) :
    Halts CTS.next CTS.halted c ↔ Halts CTS.next CTS.halted (Code.epoch c k) := by
  rw [←Code.source]
  constructor
  · rintro ⟨j,h⟩
    refine ⟨j,?_⟩
    rw [←Code.plus,Nat.add_comm,Code.plus]
    generalize iterateSource CTS.next c j=u at h ⊢
    generalize Code.elapsed c k=n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [iterateSource,show CTS.next u=u by unfold CTS.halted at h;rw [CTS.next,h]]
      exact ih
  rintro ⟨j,h⟩
  exact ⟨Code.elapsed c k+j,by rw [Code.plus];exact h⟩

theorem halts (bs : Word) :
    Halts CTS.next CTS.halted (source bs) ↔ bs.count false%2=1 := by
  rw [transfer _ 3,third]
  by_cases v : bs.count false%2=0
  · rw [decide_eq_true v]
    have a : amount bs/2*2=amount bs/2*2-1+1 := by unfold amount;omega
    rw [a]
    exact iff_of_false (fun h => Bool.noConfusion
      ((Choice.halt (amount bs/2*2-1) true).mp h)) (by omega)
  rw [decide_eq_false v]
  apply iff_of_true _ (by omega)
  have h := Lanes.flatten (amount bs/2*2) 0
  rw [show Choice.zeros 0=[] from rfl,List.append_nil] at h
  exact h

end Rule30.LampStop.Shuttle
