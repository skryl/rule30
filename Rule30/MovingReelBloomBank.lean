import Rule30.MovingReelBloomPatch

/-!
An entire true-half Track sweep. The two raw lanes are stored
separately. The odd lane drives the generated output and the fixed
test. The even lane remains in the physical suffix for later reads.
-/
namespace Rule30.MovingReel.Bloom
open HiddenTile.Ivy.Fifo (Word)
open Gauge (heard)
open Ballot (Marked probe)
open DoubleRelay.Bobbin.Track (thin thin_length thin_at thin_tail machine substitute emit)

def odd (v : Word) := thin v.tail
def bank (v : Word) (y : Row) := trial (odd v) (field (thin v) y)
def returned (v : Word) (y : Row) := run (bank v y) (ticksOut (odd v)+143)

variable {v : Word} {y : Row} {n i : Nat}

theorem bankSafe (v : Word) (a : Safe y) : Safe (bank v y) :=
  (a.field (thin v)).check.field (odd v)

theorem bankPatch (v : Word) (p : Patch y n) : Patch (bank v y) (n+v.length+1) := by
  apply ((p.field (thin v)).check.field (odd v)).expand
  rw [odd,thin_length,thin_length,List.length_tail];omega

theorem actual (v : Word) :
    (machine program).turn (true,v)=(decide (v.length%2=0),image (odd v)) := by
  rw [substitute];rfl

theorem next (v : Word) (a : Safe y) (l : i<((machine program).turn (true,v)).2.length) :
    ((machine program).turn (true,v)).2[i]?=some (out (bank v y) i) := by
  rw [actual] at l ⊢
  exact render (w:=odd v) (.inl rfl) (a.field (thin v)).check.clear l

theorem report (v : Word) (a : Safe y) :
    heard (bank v y) (ticksOut (odd v)+163) (true∉odd v) :=
  answer (odd v) (a.field (thin v))

theorem retained (a : Safe y) (g : true∈odd v) :
    Marked (returned v y) (field (thin v) y) ∧
    (∀i,i<(image (thin v)).length →
      (image (thin v))[i]?=some (out (returned v y) i)) ∧
    Marked (run (returned v y) (ticksOut (thin v))) y := by
  have q : Marked (returned v y) (field (thin v) y) := by
    rw [returned,run_add]
    exact (live (a.field (thin v)) g).2.2.1
  exact ⟨q,fun _ l=>render (.inr q) a.clear l,marked q a.clear⟩

theorem erased (a : Safe y) (g : true∉odd v) :
    let x := run (bank v y) (ticksOut (odd v)+132)
    x 9=false ∧ Rotor.Front.Pair.Compass.Queue.Flare.first x 31 ∧
    Marked (run (Spark.altered x) 11) (field (thin v) y) ∧ Quiet (Spark.altered x) :=
  veto (a.field (thin v)) g

theorem unmix {x : Word} (g : image (odd x)=image (odd v))
    (h : image (thin x)=image (thin v)) : x=v := by
  have j := injective g
  have k := injective h
  apply List.ext_getElem?
  intro t
  by_cases e : t%2=0
  · rw [show t=2*(t/2) by omega,←thin_at,←thin_at,k]
  unfold odd at j
  rw [show t=2*(t/2)+1 by omega,←thin_tail,←thin_tail,j]

end Rule30.MovingReel.Bloom
