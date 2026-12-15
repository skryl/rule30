import Rule30.DoubleRelayBitsWire

/-!
A fixed two-counter program visits its common X-zero instruction
with every prescribed finite sequence of outcomes. Changing the
selector at any visit leaves the comparison intact, complements the
occupied side at each later visit and reverses the stationary alarm.
-/
namespace Rule30.Two.RelayBits
open Feedback.Wall
open Choice (center)
open Choice.Index (tag)

def fork (x y w : Nat) (g e : Bool) :=
  change (run (install x y g) (1040*(slots x y-2*w))) (2*w) (padding x y) e

theorem decisive (x y w : Nat) (g e : Bool) (h : Prefix (gap x y) w)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let a := fork x y w g e
    let c := center (2*w) (padding x y)
    let p := lane x y g w
    current a b=some (branch w p) ∧ a (c+72)=(p ^^ e) ∧ a (c+74)=p ∧
    (∀ j, Prefix (gap x y) j → j<w →
      let t := 1040*(2*w-2*j)
      let r := lane x y g j ^^ e
      let z := run a t
      let d := center (2*j) (padding x y)
      current z b=some (branch j r) ∧ z (d+72)=r ∧ z (d+74)=r) ∧
    (detector.eventually a ↔ (result x y g ^^ e)=false) := by
  have pos := h.bounds.1
  have size := Stage.entry_size _ pos
  have l : 0<(Stage.entry w).left := by omega
  have o := enter (Stage.entry_valid h) (Stage.entry_later w) g
  have v := o.respond e l hb
  dsimp only at v ⊢
  rw [pass,size,Stage.entry_group _ pos,entry_test _ pos] at v
  obtain ⟨a,b0,c,k,d⟩ := v
  refine ⟨a,b0,c,?_,?_⟩
  · intro j p lt
    have r := Stage.lower _ l
    have s := k.branch j p (by omega) hb
    dsimp only at s
    rw [← run_add,show 1036+(1040*((Stage.entry w).next.left-2*j)+4)=
        1040*(2*w-2*j) by omega,
      show (result x y g ^^ e ^^ parity j)=(lane x y g j ^^ e) by
        unfold lane
        cases result x y g <;> cases e <;> cases parity j <;> rfl] at s
    exact s
  constructor
  · rintro ⟨t,a0⟩;exact ((d t).mp a0).2
  intro u
  exact ⟨_,(d (Choice.time (2*w) (padding x y)-4)).mpr
    ⟨by unfold Choice.time;omega,u⟩⟩

end Rule30.Two.RelayBits
