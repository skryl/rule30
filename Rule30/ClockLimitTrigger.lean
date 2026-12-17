import Rule30.ClockLimitStates

/-!
Changing one high to low in an idle turn block advances the clock
pulse. All earlier outputs of that block remain exactly on the
quiet clock, including the neighbor which might affect the tape.
-/
namespace Rule30.ClockLimit
open ForwardLoom.Weave (Block Cold Hot field phase pair pulse tip)
open ForwardLoom.Weave.Block
open HiddenTile (Strip tick)
open Ruler (frame)

def toggle (x : Row) (r : Int) : Row :=
  fun i => x i ^^ decide (r=i)

theorem isolated (x : Row) (r i : Int) : toggle x r i≠x i ↔ r=i := by
  by_cases e : r=i <;> simp [toggle,e]

def wave : Nat → Nat
  | 0 => field turn 2 ^^^ 2^178
  | t+1 => tick (wave t)

set_option exponentiation.threshold 2048
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem spot : (field turn 2).testBit 178=true := by decide +kernel

theorem unchanged : ∀ t : Fin 130, wave t % 4 = pair t := by decide +kernel

theorem emerges : wave 130 % 2^34 = tip true := by decide +kernel

variable {x : Row} {r : Int} {bs : List Block}

theorem region (h : Strip x r 1242 (field turn 2)) (t : Nat) :
    Strip (frame (toggle x (r+178)) t) r (1242-2*t) (wave t) := by
  induction t with
  | zero =>
    intro i hi
    rw [Ruler.origin,toggle,h i (by omega),wave,Nat.testBit_xor,Nat.testBit_two_pow]
    simp only [show r+178=r+↑i ↔ 178=i by omega]
  | succ t ih =>
    rw [wave,show 1242-2*(t+1)=1242-2*t-2 by omega]
    exact ih.next

theorem trigger (h : Strip x r 1242 (field turn 2)) (g : Cold x r 0 bs) :
    x (r+178)=true ∧
    Hot (frame (toggle x (r+178)) 130) r true bs := by
  have copy : Cold (toggle x (r+178)) r 0 bs := by
    suffices ∀ zs : List Block, ∀ k : Int, ∀ p : Nat, k≤r → Cold x k p zs →
        Cold (toggle x (r+178)) k p zs from this bs r 0 (by omega) g
    intro zs
    induction zs with
    | nil => intros;trivial
    | cons b zs ih =>
      intro k p l c
      constructor
      · intro i hi
        rw [toggle,decide_eq_false (by omega),Bool.xor_false]
        exact c.1 i hi
      exact ih _ _ (by omega) c.2
  have ready := copy.wait (t:=130) (fun t ht => by
    rw [Nat.zero_add]
    exact (region h t).trim (by omega) (unchanged ⟨t,ht⟩))
  exact ⟨(h 178 (by decide)).trans spot,
    ready.adjust (by decide), (region h 130).trim (by decide) emerges⟩

end Rule30.ClockLimit
