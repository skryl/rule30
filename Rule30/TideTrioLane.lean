import Rule30.TideCursorLane
import Rule30.FlareTidepoolSchedule
import Rule30.TideTrio

/-! Relate the three packed carrier windows to physical toggles
on the installed Rule 30 row and a continuously recorded detector. -/
namespace Rule30.Penta.Match.Tide
open Rotor.Front.Pair.Compass.Queue.Flare
open Tidepool (Edit Guard)
open TideKernel (blocks)
open TideKernel.Trio (short long)
open TideKernel.Cursor (ticks change skip rounds)
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
variable {x y : Row} {z u v n a t d : Nat}

def trio (u a : Nat) (f g b : Bool) : List Edit :=
  [⟨u,a,!f⟩,⟨short,↑(a+short),f != g⟩,⟨long,↑(a+short+long),g != b⟩]

theorem elapsed (u a : Nat) (f g b : Bool) :
    Edit.elapsed (trio u a f g b)=u+short+long := by
  simp [trio,Edit.elapsed,Nat.add_assoc]

theorem remote (u a : Nat) (f g b : Bool) (h : 19≤a) : Edit.Remote (trio u a f g b) := by
  intro e m
  simp [trio] at m
  rcases m with rfl|rfl|rfl <;> dsimp <;> omega

theorem tripleDrive (h : Guard x d y) : Drives y d := by
  intro n
  rw [h.quiet n 5 (.inl (by decide)),Tidepool.neighborhood (Tidepool.pool x)]

theorem tripleSwitch (h : Guard x d y) (l : Lane y z) (v a : Nat) (f : Bool) (p : 19≤a) :
    Guard x (d+v) (Echo.switch y v a f) ∧
    Lane (Echo.switch y v a f) (change (ticks z (d%11) v) a f) := by
  refine ⟨(h.advance v).switch (by omega) f,?_⟩
  have g : Lane (run y 0) z := l
  have e := g.ticks (tripleDrive h) (d%11) (by omega) v
  rw [Nat.zero_add] at e
  exact e.modifiedAt f (by omega)

theorem tripleEnd (h : Guard x d y) (l : Lane y z) (p : t%11=2) (e : d+skip d≤t) :
    run y (t-d) 6=TideKernel.score (blocks (ticks z (d%11) (skip d)) (rounds t d)) := by
  have g : Lane (run y 0) z := l
  have c := tripleDrive h
  have m := g.ticks c (d%11) (by omega) (skip d)
  have r := m.blocksAt c (by unfold skip;omega) (rounds t d)
  have s := r.endBit c (by unfold skip;omega)
  rwa [show 0+skip d+11*rounds t d+2=t-d by unfold skip rounds at *;omega] at s

theorem trioResult (x : Row) (l : Lane (Tidepool.input x) z) (f g b : Bool)
    (p : t%11=2) (e : u+short+long+skip (u+short+long)≤t) (w : 19≤a) :
    run (Edit.final 0 (trio u a f g b) (Tidepool.input x)) (t-(u+short+long)) 6=
      TideKernel.Trio.result z u a t f g b := by
  have h := Tidepool.guard x
  have d := tripleDrive h
  have src : Lane (run (Tidepool.input x) 0) z := l
  have r := (src.blocksAt d (by decide) (u/11)).ticks d 0 (by omega) (u%11)
  rw [show 0+11*(u/11)+u%11=u by omega] at r
  have c : Guard x u (Echo.switch (Tidepool.input x) u a (!f)) := by
    have q := (h.advance u).switch (a:=↑a) (by omega) (!f)
    rw [Nat.zero_add] at q
    exact q
  have r' : Lane (Echo.switch (Tidepool.input x) u a (!f))
      (change (ticks (blocks z (u/11)) 0 (u%11)) a (!f)) :=
    r.modifiedAt (!f) (by omega)
  obtain ⟨h₁,l₁⟩ := tripleSwitch c r' short (a+short) (f != g) (by omega)
  obtain ⟨h₂,l₂⟩ := tripleSwitch h₁ l₁ long (a+short+long) (g != b) (by omega)
  simp only [trio,Edit.final,Int.add_zero]
  exact tripleEnd h₂ l₂ p e

theorem trioReport (x : Row) (l : Lane (Tidepool.input x) z) (f g b : Bool)
    (p : t%11=2) (e : u+short+long+skip (u+short+long)≤t) (w : 19≤a) :
    Pin.Passage.Verdict
      (Edit.movie (Pin.shift t 6) (trio u a f g b) (Tidepool.install t x))
      (TideKernel.Trio.result z u a t f g b) (Pin.due t) := by
  have g' := Edit.report x (Or.inl p : Tidepool.Opens t) (trio u a f g b)
    (remote _ _ _ _ _ w) (by rw [elapsed];omega)
  rwa [elapsed,trioResult x l f g b p e w] at g'

end Rule30.Penta.Match.Tide
