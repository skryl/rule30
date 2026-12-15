import Rule30.CompassQueueFlareLoad

/-! An eleven-tick return acts on a two-cell register. Five actual
samples one cell higher determine the next value. -/
namespace Rule30.ForwardLoom.Register
open Rotor.Front.Pair.Compass.Queue.Flare

def letter (b c d e f : Bool) : Nat :=
  b.toNat+2*c.toNat+4*d.toNat+8*e.toNat+16*f.toNat

def packed (y : Nat) := letter (y.testBit 13)
  ((Rounds.walk y 4).testBit 13) ((Rounds.walk y 5).testBit 13)
  ((Rounds.walk y 7).testBit 13) ((Rounds.walk y 10).testBit 13)

def send (s p : Nat) := s=0 ∧ p%2=1

instance (s p : Nat) : Decidable (send s p) := by unfold send; infer_instance

def update (s p : Nat) : Nat :=
  if s=2 then
    if p=17 ∨ p=20 then 0 else
    if p=10 ∨ p=11 ∨ p=13 then 1 else
    if p=26 ∨ p=27 ∨ p=29 then 3 else 2
  else if p=14 ∨ p=15 then 1 else 2

def output (s p : Nat) := if send s p then 376 else 632+2048*update s p

def check (i : Nat) :=
  let y := 632+2048*i
  Rounds.cycle y%(if send (i%4) (packed y) then 2048 else 8192) == output (i%4) (packed y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem small : ∀ i : Fin 64, ∀ j : Fin 128, check (128*i.val+j.val)=true := by
  decide +kernel

theorem checked {i : Nat} (h : i<8192) :
    let y := 632+2048*i
    Rounds.cycle y%(if send (i%4) (packed y) then 2048 else 8192)=
      output (i%4) (packed y) := by
  have z := small ⟨i/128,by omega⟩ ⟨i%128,by omega⟩
  dsimp only at z
  rw [show 128*(i/128)+i%128=i by omega,check,beq_iff_eq] at z
  exact z

end Rule30.ForwardLoom.Register
