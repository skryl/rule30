import Rule30.PentaTollSwiftWakeThirdWindow

/-!
A reusable three-bit counter. The unknown bit e labels the
orbit's free upper phase. It is defined from a generated cell,
with no external choice at a later time.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open Carrier
set_option Elab.async false
set_option maxHeartbeats 1600000

def Turn (y : Nat → Row) (t : Nat) :=
  let u := y (t-4) 842461
  u=(!(y t 91 || y t 114)) ∧
  y (t+5) 842465=(y t 842465 ^^ u) ∧
  reg y (t+5)=(reg y t+7)%8 ∧
  (y (t+1) 842466=true ↔ reg y t=0)

variable {y : Nat → Row} {e : Bool} {s : Nat} {x : Row} {b c : Bool}

theorem size (y : Nat → Row) (t : Nat) : reg y t<8 :=
  (show ∀ a b c : Bool,value a b c<8 by decide) _ _ _

theorem Aligned.state (g : Aligned y e s) (m : Nat) (l : s+4<beat m) :
    (reg y (beat m)+m)%8=4*e.toNat := (g.truth m l).1

theorem Aligned.turn (g : Aligned y e s) (m : Nat) (l : s+4<beat m) :
    Turn y (beat m) := by
  obtain ⟨_,a,b,h⟩ := g.truth m l
  have f := g.state m l
  have p := g.state (m+1) (by unfold beat at *;omega)
  rw [show beat (m+1)=beat m+5 by unfold beat;omega] at p
  have q := size y (beat m+5)
  exact ⟨a,b,by omega,h⟩

theorem Initial.counter (g : Initial x b c) (m : Nat) :
    let z := beginAt x b c
    Turn (ray z) (beat m) ∧
    (reg (ray z) (beat m)+m)%8=4*(mode z).toNat :=
  ⟨g.transmitted.aligned.turn m (by unfold beat;omega),
    g.transmitted.aligned.state m (by unfold beat;omega)⟩

theorem Initial.recurs (g : Initial x b c) (v : Nat) (h : v<8) (n : Nat) :
    let z := beginAt x b c
    ∃ m,n≤m ∧ reg (ray z) (beat m)=v ∧ Turn (ray z) (beat m) := by
  let z := beginAt x b c
  let m := 8*n+8+4*(mode z).toNat-v
  obtain ⟨a,b⟩ := g.counter m
  change (reg (ray z) (beat m)+m)%8=4*(mode z).toNat at b
  have w := size (ray z) (beat m)
  refine ⟨m,by unfold m;omega,?_,a⟩
  change reg (ray z) (beat m)=v
  unfold m at b w ⊢
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
