import Rule30.TrackGraftOrder

/-! A pair's own occupied Y records, at the actual shifted phase of
their literal commands, append exactly that pair's next X records. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackBrake (clock stop fuse)
set_option Elab.async false

variable {d i k : Nat} {p : Pair}

def script (v : Word) := v.flatMap (table.write true)
def phaseAt (v : Word) :=
  Code.shift (p:=Weave.program table) (Weave.slot true) (v.flatMap (code true)).length

theorem middle (v : Word) : Weave.middle (script v)=v.flatMap (code true) := by
  simp only [Weave.middle,script,List.flatMap_assoc];rfl

theorem cursor (v : Word) : phaseAt v=Weave.slot (machine.walk true true v).1 := by
  rw [phaseAt,←middle,(Weave.scanned _ _ _).1,script]
  exact congrArg (fun s : Weave.State => Weave.slot s.1) (Weave.Machine.routed machine true true v)

theorem portion (v : List (Group d)) (l : k≤d) (e : (data v)[i]?=some p) :
    let u := prior d k (data v) i
    Code.emit (phaseAt u) ((part d i k p).flatMap (code true))=
      (part d i (k+1) p).flatMap (code false) := by
  dsimp only
  rw [←middle,cursor,(Weave.scanned _ _ _).2]
  have q := Weave.Machine.routed machine true
    (machine.walk true true (prior d k (data v) i)).1 (part d i k p)
  rw [show Weave.scan table (machine.walk true true (prior d k (data v) i)).1
      (script (part d i k p))=_ from q,route v l e]
  rfl

theorem physical (v : List (Group d)) (l : k≤d) (e : (data v)[i]?=some p) :
    let w := data v
    let x := load d w
    let t := clock (2*k+1)
    let left := snapshot x d t i true
    let q := Code.shift (p:=Weave.program table) (Weave.slot true) left.length
    Code.emit q (board x d t i true)=board x d (clock (2*k+2)) i false := by
  let w := data v
  let t := clock (2*k+1)
  have h : tickAt k true≤stop d := by unfold tickAt stop clock;rw [Bool.toNat_true];omega
  have r : tickAt (k+1) false≤stop d := by unfold tickAt stop clock;rw [Bool.toNat_false];omega
  have m (n : Nat) (u : n≤w.length) :
      snapshot (load d w) d t n true=(prior d k w n).flatMap (code true) := by
    unfold snapshot prior
    rw [←flat]
    induction n with
    | zero => rw [fuse,fuse]
    | succ n ih =>
      have a := List.getElem?_eq_getElem (show n<w.length by omega)
      rw [fuse,fuse,ih (by omega)]
      have g := component a h
      have s : symbol d k w n=part d n k w[n] := by simp [symbol,a]
      rw [s,show board (load d w) d t n true=_ from g]
  have g := (List.getElem?_eq_some_iff.mp e).choose
  have a := m i (by unfold w;omega)
  have b := component e h
  have c := component e r
  rw [tickAt,Bool.toNat_false,Nat.add_zero,Nat.mul_succ] at c
  rw [tickAt,Bool.toNat_true] at b
  unfold w t at a
  dsimp only
  rw [a,b,c]
  exact portion v l e

end Rule30.TrackGraft
