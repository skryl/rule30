import Rule30.PentaTollSwiftWakePulse

/-!
A suppressed one remembers the old stored bit. At every tick
from the second onward, the two unmodified descendants differ
on the stored column exactly when the pre-pulse value was one.
There is no waiting-time assumption on the next pulse.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {x : Row} {j : Int} {t : Nat}

theorem Arrives.memory (p : Arrives x j) (l : 2≤t) :
    let y := ray (drop x j) t
    y j=(ray x t j ^^ x j) ∧ (y (j-1)=true → y j=true) := by
  induction l with
  | refl =>
    dsimp only
    rw [(p.step 1 (by decide)).1,(p.step 1 (by decide)).2,p.1.write 1,
      p.reload.1,p.reload.2.1,p.reload.2.2]
    exact (show ∀ w b : Bool,
      (w ^^ (true || b))=((w ^^ !b) ^^ b) ∧
      ((w ^^ (w || true))=true → (w ^^ (true || b))=true) by decide) _ _
  | @step t l ih =>
    have h : 2≤t := l
    dsimp only at ih ⊢
    rw [(p.step t (by omega)).1,(p.step t (by omega)).2,p.1.write t]
    apply (show ∀ w b c y z : Bool,
      y=(b ^^ c) ∧ (z=true → y=true) →
      (w ^^ (z || y))=((w ^^ b) ^^ c) ∧
      ((w ^^ (w || z))=true → (w ^^ (z || y))=true) by decide)
    exact ih

theorem Arrives.fall (p : Arrives x j) (h : x j=true) (l : 1≤t) :
    ray (drop x j) t j=(!ray x t j) := by
  by_cases v : t=1
  · rw [v,p.reload.2.1,p.reload.2.2,Bool.not_not]
  rw [(p.memory (show 2≤t by omega)).1,h,Bool.xor_true]

theorem Arrives.rise (p : Arrives x j) (h : x j=false) (l : 2≤t) :
    ray (drop x j) t j=ray x t j := by
  rw [(p.memory l).1,h,Bool.xor_false]

theorem Arrives.reset (p : Arrives x j) {v : Nat} (l : 1≤v)
    (h : ray x v (j-2)=true) :
    Agree (j-1) (ray (drop x j) (v+1)) (ray x (v+1)) := by
  intro i a
  by_cases e : i=j-1
  · rw [e,(p.step v l).1,p.1 (v+1),h];rfl
  have q := p.west.after v
  rw [←Carrier.add,←Carrier.add,Nat.add_comm 1 v] at q
  exact q i (by omega)

theorem Arrives.merge (p : Arrives x j) {v : Nat} (l : 1≤v)
    (h : ray x v (j-2)=true) (e : x j=false) :
    Agree j (ray (drop x j) (v+1)) (ray x (v+1)) := by
  intro i a
  by_cases f : i=j
  · rw [f,p.rise e (by omega)]
  exact p.reset l h i (by omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
