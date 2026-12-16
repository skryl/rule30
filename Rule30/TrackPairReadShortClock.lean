import Rule30.TrackPairReadShortBound

/-! Short schedule in arithmetic form. The matrix calculation now uses
more bits than the short timestamp. The arithmetic equality does not
assume a machine model. -/
namespace Rule30.TrackPairRead.Short
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Serial (proposal nilRay base offset width scale)
set_option Elab.async false
set_option maxHeartbeats 2200000

def choose (p : CTS.Program) (t first m n x : Nat) : Int :=
  let q := panel p
  let i := epoch q t-first
  if t=start q first then q.source else
  if i<size q (3*n) then
    match Wide.plan p n x with
    | none => nilRay p
    | some d =>
      if t=appointed m (first+i) (d+height n*7) false ∨
         t=appointed m (first+i) (d+height n*3) true
      then offset q i else nilRay p
  else nilRay p

def address (p : CTS.Program) (t : Nat) : Int :=
  let q := panel p
  let e := epoch q t
  let n := count q e
  let a := width q n
  let b := e/a%2^n
  let m := 2^n+b
  let k := Wide.drop m
  choose p t (a*m) n (n-k) (b/2^k)

theorem chooseCorrect (p : CTS.Program) (t : Nat) (z : Word) :
    choose p t (base (panel p) z) z.length (proposal z).length (Wide.bits (proposal z))=
      select p t z (epoch (panel p) t-base (panel p) z) := by
  simp only [choose,select,beginAt,Serial.capacity,Serial.ready,Wide.planCorrect,
    day,Serial.slot,Serial.date,Bool.false_eq_true,if_false,if_true]
  split
  · rfl
  split
  · rename_i a
    by_cases l : (written p (proposal z)).length≤(proposal z).length <;> simp [a,l]
  rename_i a
  simp [a]

theorem addressCorrect (p : CTS.Program) (t : Nat) : address p t=ray p t := by
  let q := panel p
  let n := count q (epoch q t)
  let x := epoch q t/width q n
  have l := (Wide.unpacked n x).1
  obtain ⟨u,v,w⟩ := Wide.fromLabel n x
  have b : width q n*(2^n+x%2^n)=base q (Serial.unpack n x) := by
    rw [Serial.base,l,u]
  simp only [address]
  rw [b,v,w]
  exact (congrArg (fun m => choose p t (base q (Serial.unpack n x)) m
    (proposal (Serial.unpack n x)).length (Wide.bits (proposal (Serial.unpack n x)))) l.symm).trans
      (chooseCorrect p t _)

def path (p : CTS.Program) (t : Nat) : Int :=
  let u := (t+3)/Four.stride p
  let j := (t+3)%Four.stride p
  if j=3 then address p u+t else Four.fixed p (Four.word (u%3) false j)+t

def wire (p : CTS.Program) (x : Row) (t : Nat) := run x t (path p t)
def rings (p : CTS.Program) (x : Row) := Four.hit Four.State.armed (wire p x)

theorem same (p : CTS.Program) (w : Word) :
    wire p ((Queue.code p).row w)=Four.stream (Four.stride p) (signal p ((Queue.code p).row w)) := by
  funext t
  simp only [wire,path,Four.stream,Four.full]
  split
  · rename_i e
    have a := Nat.div_add_mod (t+3) (Four.stride p)
    rw [e] at a
    have v : Four.stride p*((t+3)/Four.stride p)=t := by omega
    rw [Four.word,if_pos e,addressCorrect]
    change run _ t _=run _ (Four.stride p*((t+3)/Four.stride p))
      (ray p ((t+3)/Four.stride p)+↑(Four.stride p*((t+3)/Four.stride p)))
    rw [v]
  rename_i e
  rw [Four.edge,Four.word,Four.word,if_neg e,if_neg e]

theorem atTick (p : CTS.Program) (w : Word) (t : Nat) :
    rings p ((Queue.code p).row w) t=true ↔
      ∃u,t=Four.stride p*u ∧ Serial.fires (signal p ((Queue.code p).row w)) u=true := by
  rw [rings,same,Four.coincidence _ (Four.enough p)]

end Rule30.TrackPairRead.Short
