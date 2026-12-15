import Rule30.ForwardLoomEscortPrelude
import Rule30.ForwardLoomDuelLayout

/-! Install the requested comparison against a moving ray.
The terminal comparison stripe is common to both answers. The
prelude uses the upper input's ordinary boundary traces. -/
namespace Rule30.ForwardLoom.Escort
open Weave
open Rotor.Front.Pair.Compass.Queue.Flare
open Quick.Seven.Library.Steer.Back (repair restore)
open Scale (detector)
open Ruler (frame)

variable (w : Script) (k t : Nat) (x : Row)

def stage := repair x t (key w t-1) (targetRow w k t (run x t))

theorem arrives :
    run (stage w k t x) t=targetRow w k t (run x t) ∧
    ∀ u≤t, ∀ i>key w t-1-↑t+↑u, run (stage w k t x) u i=run x u i := by
  apply restore
  intro i hi
  exact above _ _ _ (by unfold key at hi;omega)

theorem dummy (y : Row) :
    stage w k (t+1) x=repair x (t+1) (key w (t+1)-1) (targetRow w k (t+1) y) := by
  have e : ∀ i≤key w (t+1)-1,
      targetRow w k (t+1) (run x (t+1)) i=targetRow w k (t+1) y i :=
    fun i hi => below _ _ _ _ (by unfold key at hi;omega)
  rw [stage,repair,repair,Key.identical e]

theorem kept (u : Nat) (i : Int) (h : key w t-↑t≤i) :
    frame (stage w k t x) u i=frame x u i := by
  apply Ruler.same _ _ _ h
  exact fun i hi => (arrives w k t x).2 0 (by omega) _ (by omega)

theorem earlier {u : Nat} (l : u≤t) :
    ¬detector.fires (run (stage w k t x) u) :=
  dark w k t _ (arrives w k t x).1 l

theorem physical :
    detector.eventually (stage w k t x) ↔ score w (run x t (key w t))<k := by
  rw [←outcome w k t (run x t),←(arrives w k t x).1]
  constructor
  · rintro ⟨u,f⟩
    by_cases b : u≤t
    · exact False.elim (earlier w k t x b f)
    exact ⟨u-t,by rw [←run_add,Nat.add_sub_of_le (by omega : t≤u)];exact f⟩
  rintro ⟨u,f⟩
  exact ⟨t+u,by rwa [run_add]⟩

theorem change :
    detector.eventually (edit (run (stage w k t x) t) (Scale.start (guard t w))) ↔
      score w (!(run x t (key w t)))<k := by
  rw [(arrives w k t x).1]
  let y := edit (run x t) (Scale.start (guard t w))
  have g : edit (targetRow w k t (run x t)) (Scale.start (guard t w))=targetRow w k t y := by
    funext i
    by_cases a : i<key w t
    · rw [edit,if_neg (by unfold key Scale.pin at a;omega),targetRow,targetRow,
        below _ y _ _ a]
    rw [edit,targetRow,targetRow,above _ _ _ (by unfold key at a;omega),
      above _ _ _ (by unfold key at a;omega)]
    rfl
  rw [g,outcome,show y (key w t)=(!(run x t (key w t))) by rw [show y=edit (run x t)
    (Scale.start (guard t w)) from rfl,edit,if_pos (show key w t=Scale.start (guard t w)+957 from rfl)]]

def top (w : Script) (k t : Nat) : Int := -9-32*↑(Scale.stop (guard t w) (k+t))-32*↑t
def phase0 (w : Script) (k t : Nat) : Int := 18-71*↑(Scale.stop (guard t w) (k+t))-71*↑t
def edge (w : Script) (k t : Nat) : Int := top w k t-((phase0 w k t-47)%143)

theorem wall : Base (stage w k t x) (edge w k t) 47 := by
  have z : Base (run (stage w k t x) t) (-9-32*↑(Scale.stop (guard t w) (k+t)))
      (18-71*↑(Scale.stop (guard t w) (k+t))) := by
    rw [(arrives w k t x).1]
    exact west _ _ _
  have y : Base (stage w k t x) (top w k t) (phase0 w k t) := Back.past z
  intro i hi
  unfold edge at hi ⊢
  rw [y _ (by omega)]
  exact same (by omega)

end Rule30.ForwardLoom.Escort
