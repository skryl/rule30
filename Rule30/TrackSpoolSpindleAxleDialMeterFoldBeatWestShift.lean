import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestImpact

/-!
The eight cells from the generated result eastwards. The seven
extra sites are arbitrary when the program finishes. A short
forced evolution makes the outgoing gate independent of them.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
open Packet (Has)
open Ruler (frame)
set_option maxRecDepth 5600
set_option maxHeartbeats 3500000

def wireBit (i : Nat) := if i%4=1 ∨ i%4=2 then 1 else 0
def step8 (i v : Nat) := Packet.evolve (Plan.Packed.join 1 2 (wireBit i) v) 1 % 256
def forward (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => step8 i (forward x i)
def pack (x : Row) := Plan.Packed.pack (fun j=>x (15+↑j)) 8

structure Released (x : Row) (t : Nat) (b : Bool) : Prop where
  phase : t%4=3
  held : Gates.Held x t b

variable {x : Row} {t n : Nat} {w : Script} {b : Bool}

theorem Loaded.released (h : Loaded x n w b) (a : 4∣n) :
    Released x (Gates.done n w) (Gates.result w b) :=
  ⟨by unfold Gates.done;omega,h.held⟩

theorem packed (x : Row) : Has x 15 8 (pack x) := by
  intro i l
  rw [pack,Plan.Packed.pack_bit,decide_eq_true l,Bool.true_and]

theorem bound (x : Row) : pack x<256 := Plan.Packed.pack_lt _ _

theorem Released.clock (h : Released x t b) (i : Nat) :
    Has (ray x (t+i)) 13 2 (wireBit i) := by
  have u : ∀s:Fin 4,∀k:Fin 2,(wireBit s.val).testBit k.val=
      ray Carrier.background ((3+s.val)%4) (13+↑k.val) := by decide +kernel
  intro k l
  rw [Carrier.add,(h.held.prior.after i) _ (by omega),←Carrier.add,reduce]
  have a := u ⟨i%4,by omega⟩ ⟨k,l⟩
  dsimp only [Gates.phase] at a ⊢
  rwa [show (3+i%4)%4=(t+i)%4 by have := h.phase;omega,
    show wireBit (i%4)=wireBit i by unfold wireBit;rw [Nat.mod_mod]] at a

theorem Released.propagate (h : Released x t b) {s : Nat} (a : 4∣s) {q : Nat}
    (p : Has (ray x (t+s)) 15 8 q) (i : Nat) :
    Has (ray x (t+s+i)) 15 8 (forward q i) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    have c := h.clock (s+i)
    rw [←Nat.add_assoc,show wireBit (s+i)=wireBit i by
      unfold wireBit;rw [show (s+i)%4=i%4 by omega]] at c
    have d : Has (ray x (t+s+i)) 13 10 (Plan.Packed.join 1 2 (wireBit i) (forward q i)) :=
      c.append ih
    have f := Dial.advance (b:=8) d 1 (by omega)
    rw [←Nat.add_assoc,Carrier.add]
    intro j l
    rw [forward,step8,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow,
      decide_eq_true l,Bool.true_and,f _ l,frame,
      show (13:Int)+↑j+↑(1:Nat)=15+↑j-↑(1:Nat) by omega]
    rfl

theorem Released.launch (h : Released x t b) (i : Nat) :
    Has (ray x (t+i)) 15 8 (forward (pack (ray x t)) i) := by
  exact h.propagate (s:=0) (by decide) (packed _) i

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
