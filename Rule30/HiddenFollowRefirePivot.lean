import Rule30.HiddenFollowRefireGate

/-!
The pivot computes OR at physical site zero. The unedited trajectory
then takes the corresponding route. In a separate causal check, force
only this cell at tick 155. Both choices select the expected route
for every earlier input, preserving the arbitrary remaining tape.
-/
namespace Rule30.HiddenFollow.Loop.Refire.Pivot
open HiddenTile HiddenTile.Relay
open Ruler (frame)
open Gate (pivot)

def edited (a b : Bool) (w : Data) (d : Bool) :=
  put (run (pivot.row a b w) 155) 0 d

def word (a b d : Bool) :=
  Cascade.change (play (pivot.seed a b) 155) 91 d

def index : Bool → Bool → Bool → Nat
  | false, false, false => 69
  | false, false, true => 21
  | false, true, false => 12
  | false, true, true => 9
  | true, _, false => 14
  | true, false, true => 73
  | true, true, true => 9

def onward (d : Bool) := 67+17*d.toNat

theorem raw : ∀ a b, (play (pivot.seed a b) 155).testBit 91=(a || b) := by decide +kernel

set_option maxRecDepth 4096 in
theorem verified : ∀ a b d, accepts (word a b d) (onward d) (index a b d) 205=true := by
  decide +kernel

theorem cell (a b : Bool) (w : Data) : run (pivot.row a b w) 155 0=(a || b) := by
  have q := (pivot.placed a b w).track 155 91
  rw [frame,show pivot.origin+↑(91:Nat)+↑(155:Nat)=0 by decide,raw] at q
  exact q

theorem natural (a b : Bool) (w : Data) :
    Pulse (pivot.row a b w) (-78) (69+17*a.toNat) ∧
    Pulse (pivot.row a b w) (-246) (222+17*(run (pivot.row a b w) 155 0).toNat) := by
  rw [cell]
  exact ⟨pivot.first a b w,pivot.again a b w⟩

theorem upper (a b : Bool) (w : Data) (d : Bool) : East (edited a b w d) (-91) (word a b d) := by
  intro k
  have q := (pivot.placed a b w).track 155 k
  rw [frame,show pivot.origin= -246 by decide,
    show (-246:Int)+↑k+↑(155:Nat)= -91+↑k by omega] at q
  rw [edited,put,word,Cascade.change_bit,q]
  by_cases l : k=91
  · rw [if_pos l,if_pos (by omega)]
  rw [if_neg l,if_neg (by omega)]

theorem lower (a b : Bool) (w : Data) (d : Bool) : Cold (edited a b w d) (-91) w 205 := by
  have m : 155≤pivot.second a b := by cases a <;> cases b <;> decide
  have h := (pivot.again a b w).1.lower (pivot.idle a b w) m
  intro i l
  rw [edited,put,if_neg (by omega)]
  rw [show pivot.origin= -246 by decide] at h
  have z := h (i-155) (by omega)
  rw [frame,show i-155+↑(155:Nat)=i by omega,show i-155-(-246)=i-(-91) by omega] at z
  exact z

theorem causal (a b : Bool) (w : Data) (d : Bool) :
    Pulse (edited a b w d) (-91) (onward d) 205 ∧
    ∀ n : Nat, Warm (frame (edited a b w d) (onward d+68*n)) (-91-78*↑n)
      (fun i => w (i+n)) := by
  have h := upper a b w d
  refine ⟨h.pulse (verified a b d),fun n => ?_⟩
  rw [Ruler.add]
  exact (h.warm (lower a b w d) (verified a b d)).travel n

end Rule30.HiddenFollow.Loop.Refire.Pivot
