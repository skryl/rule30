import Rule30.QueueDialFoldSource

/-! A retiming interface for the existing Frontier transmitter.
The new source has its own literal initial tape and its own moves.
Only the last comparison and subsequent source states coincide. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto
open Flare.Focus.Path (state live plus)

structure Request where
  w : Word
  b : Bool
  v : Word
  longer : Frontier.length w.length<v.length
  same : iterateSource CTS.next (Copper.Pad.first v) (Frontier.command w.length)=
    Copper.Pad.first (Parity.result (Parity.bit w b))

def request (d : Nat) (w : Word) (b : Bool) : Request :=
  ⟨label d w,b,input d w b,(compare d w b).1,completed d w b⟩

variable (q : Request)

def k := Frontier.command q.w.length
def result := Parity.bit q.w q.b
def initial := Copper.Pad.first q.v
def current := iterateSource CTS.next (initial q)
def entry := Binary.age 0 q.v
def delta := entry q-Frontier.entry q.w q.b
def strobe := Binary.elapsed Copper.Pad.program q.v
def activation := strobe q (k q)

theorem forward : Frontier.entry q.w q.b<entry q := by
  have h : (Frontier.data q.w q.b).length<q.v.length := by
    rw [Frontier.size];exact q.longer
  have z := Nat.pow_le_pow_right (by decide : 0<2)
    (show (Frontier.data q.w q.b).length+1≤q.v.length from h)
  have a := (Binary.bounds (Frontier.data q.w q.b)).2
  have b := (Binary.bounds q.v).1
  rw [Frontier.entry,entry,Binary.age,Binary.age,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  omega

theorem adjusted : Frontier.entry q.w q.b+delta q=entry q := by
  rw [delta,Nat.add_sub_of_le (Nat.le_of_lt (forward q))]

theorem compared :
    current q (k q)=Copper.Pad.first (Parity.result (result q)) := q.same

theorem suffix (i : Nat) :
    current q (k q+i)=Frontier.current q.w q.b (k q+i) := by
  have g : Frontier.current q.w q.b (k q)=Copper.Pad.first (Parity.result (result q)) :=
    Frontier.completed _ _
  rw [current,plus,←current,compared,Frontier.current,Flare.Focus.Path.state,plus]
  change _=iterateSource CTS.next (Frontier.current q.w q.b (k q)) i
  rw [g]

private theorem absent {s : CTS.Config Copper.Pad.program} (h : CTS.halted s) (i : Nat) :
    CTS.halted (iterateSource CTS.next s i) := by
  have e : CTS.next s=s := by
    cases s with
    | mk p w =>
      change w=[] at h
      rw [h];rfl
  induction i with
  | zero => exact h
  | succ i ih => rw [iterateSource,e];exact ih

theorem before : live Copper.Pad.program q.v (k q+1) := by
  intro i l h
  have z := absent h (k q-i)
  rw [Flare.Focus.Path.state,←plus,Nat.add_sub_of_le (by omega : i≤k q)] at z
  change CTS.halted (current q (k q)) at z
  rw [compared] at z
  cases e : result q <;> rw [e] at z <;> exact List.cons_ne_nil _ _ z

theorem forever (h : result q=true) (i : Nat) : ¬CTS.halted (current q i) := by
  intro g
  have z := absent g (k q)
  rw [current,←plus,Nat.add_comm,←current,suffix] at z
  exact Frontier.productive q.w q.b h _ z

theorem drain (h : result q=false) : CTS.halted (current q (k q+1)) := by
  rw [suffix]
  exact Frontier.drain _ _ h

theorem verdict : Halts CTS.next CTS.halted (initial q) ↔ result q=false := by
  cases e : result q
  · exact iff_of_true ⟨_,drain q e⟩ rfl
  exact iff_of_false (fun ⟨i,h⟩ => forever q e i h) (by decide)

theorem elapsedAge (i : Nat) (h : live Copper.Pad.program q.v i) :
    entry q+strobe q i=Binary.age i (current q i).tape := by
  let c : Fast.Clock := { Frontier.sender Frontier.fixed q.w q.b with E := entry q }
  exact (Binary.reaches (c:=c) rfl h).2.1

theorem postTime (i : Nat) (l : live Copper.Pad.program q.v (k q+i)) :
    delta q+strobe q (k q+i)=Frontier.time q.w q.b (k q+i) := by
  have h := elapsedAge q _ l
  rw [suffix,←adjusted, Nat.add_assoc] at h
  change _=Binary.age _ (Frontier.current q.w q.b _).tape-Frontier.entry q.w q.b
  omega

theorem dated : delta q+activation q=Frontier.activation q.w q.b := by
  have e := elapsedAge q (k q) (fun j l => before q j (by omega))
  rw [compared,←adjusted] at e
  have g : Frontier.entry q.w q.b+Frontier.activation q.w q.b=
      Binary.age (k q) (Parity.result (result q)) := Frontier.activationAge _ _
  change Frontier.entry q.w q.b+delta q+activation q=
    Binary.age (k q) (Parity.result (result q)) at e
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
