import Rule30.HiddenTilePineChain

/-! Transport the final state into a fixed six-site detector. The
clock region is chosen by the job count. It proves quiet on every
tick preceding the readout, including all intervening Queue jobs. -/
namespace Rule30.HiddenTile.Pine
open Difference.Pivot (detector Outcome answer due outcome)
open Difference.Pivot.Port (port origin dock contact margin)

def width (k : Nat) := 80+10797*k
def start (k : Nat) := port (width k)+7156*↑k
def stop (n d : Nat) := contact n d+20
def date (k : Nat) := stop (width k) (elapsed k)
def deck (n : Nat) := dock false true n
def anchor (n k : Nat) := port n+7156*↑k

variable {x : Row} {s b : Bool} {j : Int} {as es : List Job} {n : Nat}

theorem size (k : Nat) : 11*(elapsed k+69)+40≤10*width k := by
  unfold elapsed width
  omega

theorem endAt (n k : Nat) : atSite (anchor n k) k=port n := by
  unfold atSite anchor;omega

theorem advance (n : Nat) (as es : List Job) :
    atSite (anchor n (as++es).length) as.length=anchor n es.length := by
  unfold anchor atSite
  rw [List.length_append];omega

theorem State.final (g : State x (anchor n es.length) s es (deck n)) :
    Difference.Pivot.Port.Final (run x (elapsed es.length+69))
      false true n (result s es) := by
  have u := g.finish
  dsimp only at u
  rw [endAt] at u
  rw [run_add,←u.1]
  exact Difference.Pivot.Port.docked u.2

theorem report {t : Nat} (g : Difference.Pivot.Port.Final (run x (t+69))
    false true n b) (h : 11*(t+69)+40≤10*n) :
    Outcome x 0 b (stop n t) := by
  have v := g.alarm h
  cases b
  · unfold stop
    change Outcome x 0 false (contact n t+21) at v
    refine ⟨fun i p q => v.1 i p (by omega),?_⟩
    rw [if_neg (by decide)]
    intro i hi
    by_cases e : i<0+(contact n t+21)
    · exact v.1 i (by omega) e
    exact v.2 _ (by omega)
  exact v

theorem State.alarm (g : State x (anchor n es.length) s es (deck n))
    (h : 11*(elapsed es.length+69)+40≤10*n) :
    Outcome x 0 (result s es) (stop n (elapsed es.length)) :=
  report g.final h

theorem State.correct (g : State x (start es.length) s es (deck (width es.length))) :
    Outcome x 0 (result s es) (date es.length) :=
  g.alarm (size _)

theorem State.accept (g : State x (start es.length) s es (deck (width es.length))) :
    detector.eventually x ↔ result s es=true := outcome g.correct

theorem State.quiet (g : State x (start es.length) s es (deck (width es.length)))
    {t : Nat} (l : t<date es.length) : ¬detector.fires (run x t) :=
  g.correct.1 t (by omega) (by omega)

theorem State.replace (g : State x (start (as++es).length) s (as++es)
    (deck (width (as++es).length))) (u : Bool) :
    detector.eventually (Register.set (run x (elapsed as.length))
      (atSite (start (as++es).length) as.length) u) ↔ result u es=true := by
  have p := g.intervene u
  rw [show start (as++es).length=anchor (width (as++es).length) (as++es).length from rfl,
    advance] at p ⊢
  exact outcome (p.alarm (by rw [List.length_append];unfold width elapsed;omega))

end Rule30.HiddenTile.Pine
