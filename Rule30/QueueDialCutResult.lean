import Rule30.QueueDialCutGate
import Rule30.Cascade

/-! A single raw source word, on the fixed five-appendant table,
rules out every finite-state exact appointment selector of the
stationary stream. This does not concern alarm-only devices. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
open Pulse (Word)
open Tint (power)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000


theorem origin (k : Nat) : ForwardLoom.Bobbin.Fifo.phase (5*k)=0 := by
  apply Fin.ext
  change 5*k%5=0;omega

theorem repeats (P : Penta.Tape) (k : Nat) :
    flow (Penta.Binary.source P) Tint.endlessWord (5*k)=Tint.endlessWord := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := Penta.Binary.sweep (P:=P) (y:=[]) (x:=Tint.endlessWord)
      (t:=5*k) (w:=Tint.endlessWord) (ih.trans (List.append_nil _).symm)
    rw [origin] at h
    rw [Nat.mul_succ]
    exact h

theorem low (P : Penta.Tape) (k : Nat) :
    flow (Penta.Binary.source P) Tint.endlessWord (5*k+1)=
      false::[false,false,false,true,false,false,false,false] := by
  rw [HiddenTile.Ivy.Fifo.tick,repeats,
    show HiddenTile.Ivy.Fifo.table (Penta.Binary.source P) (5*k)=Penta.Binary.birth P (ForwardLoom.Bobbin.Fifo.phase (5*k)) from rfl,origin]
  rfl

theorem bound (N : Nat) (D : Device (Fin N)) (p : CTS.Program) (w : Word)
    (lag start : Nat) (g : precise D p w lag start) (n : Nat) (x : Word)
    (e : flow p w n=false::x) : n≤max lag start+N := by
  let a := max lag start
  let memory := fun k => state D (Tint.output p w) (cut p w n (a+k))
  obtain ⟨i,j,h,b,y⟩ := Cascade.duplicate N (fun k => (memory k).val) (fun k => (memory k).isLt)
  apply Nat.le_of_not_gt
  intro l
  have m : memory i=memory j := Fin.ext y
  exact separate D p w lag start g n (a+i) (a+j) x e (by omega) (by unfold a;omega)
    (by unfold a;omega) (by unfold a;omega) m

theorem impossible (N : Nat) (D : Device (Fin N)) (lag start : Nat) :
    ¬precise D Penta.Fixed.source Tint.endlessWord lag start := by
  intro g
  let k := max lag start+N
  have y := bound N D Penta.Fixed.source Tint.endlessWord lag start g (5*k+1)
    [false,false,false,true,false,false,false,false]
    (low (Penta.Five.payload DoubleRelay.Bobbin.Universal.program) k)
  unfold k at y;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
