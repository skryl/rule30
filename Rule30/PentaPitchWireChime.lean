import Rule30.PentaPitchWireInstant
import Rule30.PentaPitchFilm

/-! The instantaneous two-bit test on a single wire state,
specialized to Pitch's physical sender film. -/
namespace Rule30.Penta.Pitch.Wire.Train.Coil
open Triad (Token)
open Counter (Program)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096

variable {Q : Type} {p : Program Q} {c : Code Q} {d : Token Q}
  {s : Two.Config Q} {w : Supply p c d} {f : Points}

def chime (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) :=
  instant p c d s (film c (play p c d s))

theorem sameState (g : Wired p c d s w f) (l : 10≤c.size) (j : Nat) :
    let D := width c.size
    let N := (Pitch.start c s).length
    let z := loaded D N (input c s) (scanner p c d) (film c f)
    (admitAt c j && (z (39*(D*j))).back (contact (D*j)))=(f j).2 := by
  have a := taken g l j
  rw [delivered,Nat.mul_div_cancel_left _ (by have := widthLarge c;omega)] at a
  exact a

theorem two (l : Space c) (b : 10≤c.size) (p : Program Q) (d : Token Q)
    (s : Two.Config Q) :
    (∃t,chime p c d s t=true) ↔ ∃j,Pitch.flag p c d (play p c d s) j=true :=
  detects l (actual _ _ _ _) b (onFilm _ _)

theorem correct (l : Space c) (b : 10≤c.size) (p : Program Q) (d : Token Q)
    (s : Two.Config Q) :
    (∃t,chime p c d s t=true) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (two l b p d s).trans ((Pitch.detects (actual _ _ _ _)).trans (Triad.correct p s))

def board (q : Two.CM.Table) (σ : Two.CM.State) :=
  chime Universal.program Pitch.fixed dummy (Triad.instanceFor q σ)

theorem minimum (n : Nat) (a : Token (Fin n)) : 10≤(alphabet n).size := by
  have v := List.length_pos_of_mem (member a)
  change 10≤5*(table n).length+6
  omega

theorem large : 10≤Pitch.fixed.size := minimum _ dummy

theorem atZero (q : Two.CM.Table) (σ : Two.CM.State) :
    let D := width Pitch.fixed.size
    let N := (Pitch.start Pitch.fixed (Triad.instanceFor q σ)).length
    place D N (top D N)=0 ∧ place D N (lower D N)=0 ∧ lower D N<top D N :=
  origin (widthLarge _) (tapeLength large _)

theorem universal (q : Two.CM.Table) (σ : Two.CM.State) :
    (∃t,board q σ t=true) ↔ Two.CM.Terminates q σ :=
  (two (alphabetSpace Universal.size) large Universal.program dummy
    (Triad.instanceFor q σ)).trans (Pitch.universal q σ)

theorem after (l : Space c) (v : 10≤c.size) (p : Program Q) (d : Token Q)
    (s : Two.Config Q) {j : Nat} (b : Pitch.flag p c d (play p c d s) j=true) :
    ∃t,j≤t ∧ chime p c d s t=true := by
  have a := (stamp l (actual p c d s) v (onFilm _ _) _).mpr ⟨j,rfl,b⟩
  refine ⟨arrival c j+105*width c.size,?_,a⟩
  have e := widthLarge c
  have y := Nat.le_mul_of_pos_left j (show 0<width c.size by omega)
  have h := Nat.le_mul_of_pos_left (issued c.size j 4) (show 0<21*width c.size by omega)
  unfold arrival
  unfold issued at h ⊢
  omega

theorem repeated (q : Two.CM.Table) (σ : Two.CM.State) :
    (∀n,∃t,n≤t ∧ board q σ t=true) ↔ Two.CM.Terminates q σ := by
  constructor
  · intro g
    obtain ⟨t,_,b⟩ := g 0
    exact (universal q σ).mp ⟨t,b⟩
  intro a n
  obtain ⟨j,u,b⟩ := (Pitch.recurrent q σ).mpr a n
  obtain ⟨t,g,z⟩ := after (alphabetSpace Universal.size) large Universal.program dummy
    (Triad.instanceFor q σ) (j:=j) b
  exact ⟨t,Nat.le_trans u g,z⟩

end Rule30.Penta.Pitch.Wire.Train.Coil
