import Rule30.BobbinLogicReturnCyclerTwinPulse

/-! A leading bank of twos survives every quiet row. Its next output
is a literal string of appendant 2 packets, each at the new phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false

def front (k : Nat) := rep [2] k

def sourceWord (k n : Nat) : Word := Energy.literal 1 (front k++rep unit n)

def phaseOut (t m : Nat) := 1+phase m*delta (profile t).labels

theorem waiting (k : Nat) : send 1 (front k)=⟨1,front k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change send 1 (2::front k)=_
    rw [send.cons]
    change pre [2] (send 1 (front k))=_
    rw [ih]
    rfl

theorem holds (k t : Nat) : Sends (drive t) (front k) (drive t) (front k) := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [tail]
    exact ih.thenRun (Sends.row (waiting k))

theorem snapshot (k t m : Nat) :
    let x := sourceWord k (width t*m)
    read x (stamp x t)=⟨1,front k++rep (profile t).labels m⟩ := by
  have j := (holds k t).join (scaled t m)
  have r : (1:Digit)::act (front k++rep unit (width t*m)) (drive t)=drive t++[1] := by
    rw [j.1,←tail]
    rfl
  have c := Scale.closes r
  rw [j.2,show (drive t).length=t from List.length_replicate] at c
  dsimp only
  rw [Fifo.exact,sourceWord,Energy.install,c]

theorem edge (k t m : Nat) :
    let x := sourceWord k (width t*m)
    ∃v,read x (stamp x (t+1))=⟨phaseOut t m,front k++v⟩ := by
  let x := sourceWord k (width t*m)
  have e : read x (stamp x t)=⟨1,front k++rep (profile t).labels m⟩ := snapshot k t m
  refine ⟨(send 1 (rep (profile t).labels m)).ones,?_⟩
  change read x (stamp x (t+1))=_
  rw [stamp,generation,e]
  change send 1 (front k++rep (profile t).labels m)=_
  rw [send.append,waiting,pre]
  exact congrArg (fun p => State.mk p (front k++(send 1 (rep (profile t).labels m)).ones))
    (write _ _)

theorem packets (k t m : Nat) :
    let x := sourceWord k (width t*m)
    let b := stamp x (t+2)
    phase b=phaseOut t m ∧ ∃v,line source x b=children (front k)++v := by
  let x := sourceWord k (width t*m)
  obtain ⟨v,e⟩ := edge k t m
  change read x (stamp x (t+1))=_ at e
  constructor
  · change phase (stamp x (t+1+1))=_
    rw [stamp,←scan.write,←Fifo.read,e]
  refine ⟨children v,?_⟩
  change line source x (stamp x (t+1+1))=_
  rw [stamp,produced,e]
  exact List.flatMap_append

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
