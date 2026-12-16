import Rule30.CopperCarillonVeto

/-! A causal witness for every report, including all captured cycles after stabilization. In the diagnostic only site 2 changes, on one of the three returns. -/
namespace Rule30.Copper.Carillon
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (Emitter read Alarm)

set_option Elab.async false

open Token

def Witness (x : Row) (j : Nat) :=
  listen x (date j) ∧ ∀d : Nat,d=0 ∨ d=10 ∨ d=20 →
    let t := period*(j+d+1)
    let y := run x t
    t+moment (20-d)=date j+period ∧ y 2=false ∧
    watch y (moment (20-d)) ∧ ¬watch (flip y) (moment (20-d))

variable {P v : Word} {s : Stream} {H : Prop}

theorem cause (e : Row) {j : Nat} (b : hit s j) :
    Witness (start s e) j := by
  have f := (exact s e (date j)).mpr ⟨j,b,rfl⟩
  refine ⟨f,fun d h => ?_⟩
  have m : period*(j+d+1)+moment (20-d)=date j+period := by
    unfold date moment period
    omega
  have r : store s (j+d+1)=hot := by
    obtain ⟨a,u,w⟩ := contact s b
    rcases h with rfl|rfl|rfl
    · exact a
    · exact u
    exact w
  refine ⟨m,(high s e (j+d)).mpr r,?_,?_⟩
  · intro i l
    rw [←run_add,←Nat.add_assoc,m]
    exact f.2 _ l
  intro q
  have t := delivered s e (j+d)
  rw [r] at t
  have u := consecutive (change t) (20-d) q
  have z := b.1
  rw [muted _ _ _ (by omega) (by
    intro i l v w
    obtain y|y : i=j+8 ∨ i=j+16 := by omega
    · rw [y];exact b.2.2.1
    rw [y];exact b.2.2.2),mark,quiet,if_neg (by omega)] at u
  contradiction

theorem live (h : Emitter P v H) (a : Feeds P v s) (e : Row) :
    (∃j,∀i,Witness (start s e) (j+40*i)) ↔ H := by
  constructor
  · rintro ⟨j,w⟩
    exact authentic h a.1 e (w 0).1
  intro u
  obtain ⟨j,w⟩ := lock h u
  exact ⟨j,fun i => cause e (valid h a (shift w i))⟩

theorem captured (h : Emitter P v H) (a : Feeds P v s) (e : Row) {j : Nat}
    (l : Locked P v j) (n i : Nat) (b : j+40*i+20<n) :
    Witness (start (clip s n) e) (j+40*i) :=
  cause e ((clipped s n _).mpr ⟨valid h a (shift l i),b⟩)

end Rule30.Copper.Carillon
