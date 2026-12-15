import Rule30.CyclicBankFixture

/-! A precise limit of the direct encoding. One fixed local event
cannot handle all even input words, because two widely separated
editable bits cannot both affect any bounded observation. This says
nothing against a different memory architecture. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

abbrev Window (height width : Nat) := Fin height → Fin width → Bool

def window (height width : Nat) (x : Row) (j : Int) (t : Nat) : Window height width :=
  fun u k => run x (t+u.val) (j+↑k.val)

/-- Even arbitrarily late observations use only a bounded-width
piece of the initial data, translated to the west. -/
theorem window.locality (u v : List Record) (j : Int) (t h w : Nat)
    (e : ∀ i : Int, j-17*↑(t/17)-16-↑h≤i → i≤j-17*↑(t/17)+↑w+16+↑h →
      seed u i=seed v i) :
    window h w (seed u) j t=window h w (seed v) j t := by
  funext a b
  have t0 := a.isLt
  have w0 := b.isLt
  rw [window,window,show t+a.val=17*(t/17)+(t%17+a.val) by omega,
    run_add (seed u),run_add (seed v)]
  apply light_cone
  intro l lo hi
  have r (q : List Record) :
      run (seed q) (17*(t/17)) l=seed q (l-17*↑(t/17)) := by
    have c := returnRow (tape q) (t/17) (l-17*↑(t/17))
    rw [Int.sub_add_cancel] at c
    exact c
  rw [r,r]
  exact e _ (by omega) (by omega)

open Fixture in
theorem miss (h w : Nat) (j : Int) (t : Nat) :
    let m := h+w
    let observed := fun a b => window h w (seed (compile (data m a b))) j t
    observed false false=observed true false ∨ observed false false=observed false true := by
  dsimp only
  by_cases p : j-17*↑(t/17)+↑w+16+↑h<pin 1
  · left
    apply window.locality
    intro i l r
    rw [←first,edit,if_neg (by omega)]
  right
  apply window.locality
  intro i l r
  rw [←last,edit,if_neg (by unfold pin at *;omega)]

open Fixture in
/-- One fixed local event cannot recognize halting on *all* even inputs
for this direct encoding, even if it sees multiple ticks and is allowed
to depend on the time. The obstruction is specific to this bank. -/
theorem obstruction (h w : Nat) (j : Int) (event : Nat → Window h w → Prop) :
    ¬ ∀ v : List Bool, v.length%2=0 →
      (Stops (beginTape v) ↔ ∃ t, event t (window h w (seed (compile v)) j t)) := by
  intro e
  let m := h+w
  obtain ⟨t,u⟩ := (e _ (even m false false)).mp ((test _ _ _).mpr ⟨rfl,rfl⟩)
  rcases miss h w j t with a|a
  · have z := (e _ (even m true false)).mpr ⟨t,Eq.mp (congrArg (event t) a) u⟩
    exact Bool.noConfusion ((test _ _ _).mp z).1
  have z := (e _ (even m false true)).mpr ⟨t,Eq.mp (congrArg (event t) a) u⟩
  exact Bool.noConfusion ((test _ _ _).mp z).2

theorem noDetector (d : Detector) :
    ¬ ∀ v : List Bool, v.length%2=0 →
      (Stops (beginTape v) ↔ d.eventually (seed (compile v))) := by
  exact obstruction 1 d.pattern.length d.start (fun _ x => ∀ k, x 0 k=d.pattern.get k)

end Rule30.CyclicBank
