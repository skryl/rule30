import Rule30.GridRevisitPhaseXorLoad

/-!
The western receiver has one possible alarm time independent of
all input values. All gates operate on the same unedited orbit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Xor
open HiddenFollow.Phase
open HiddenTile.Register (detector)
open Bridge (Arrival)
open Ruler (frame)

def steps (n : Nat) := 5836+1776*n
def parity (d x : Bool) (u : List Bool) := u.foldl (· ^^ ·) (d ^^ x)
def row (d x : Bool) (u : List Bool) := model (steps u.length) d x u
def date (n : Nat) := Dock.date (steps n)

variable {z : Row} {D : Nat} {d x : Bool} {u : List Bool}

theorem Loaded.station (h : Loaded z D d x []) :
    Cold z (port D 0) 1197 (Fold.program true []) := by
  apply (cold (terminal D) (port D 0) 1197 (Fold.program true [])).congr
  intro i l
  rw [h.2 i l,west]

theorem Loaded.band (h : Loaded z D d x u) : Cold z (port D u.length) 1197 [true] := by
  cases u with
  | nil =>
    have e := h.station
    rw [Fold.program,Cold] at e
    rw [Cold];exact ⟨e.1,trivial⟩
  | cons y u =>
    let j := port D (u.length+1)
    have b : Cold (stage j) j 1197 [true,true] := cold _ _ _ _
    rw [Cold] at b ⊢
    refine ⟨fun i l => ?_,trivial⟩
    have q : span true=1194 := rfl
    change z (j-↑(span true)+↑i)=_
    rw [h.2 _ (by change j-↑(span true)+↑i<j;omega),west]
    dsimp only
    rw [if_neg (by omega)]
    exact b.1 i l

theorem Loaded.read (h : Loaded z D d x u) :
    run z 1123 (port D u.length+448)=(d ^^ x) := by
  have e := (h.1.live h.band).1.raw
  rw [frame,show port D u.length-1194+519+↑(1123:Nat)=port D u.length+448 by omega] at e
  exact e

theorem Loaded.cross (h : Loaded z D d x []) :
    Arrival z (Dock.port D-↑(5836:Nat)) 1288 .low (5836+34*(!(d ^^ x)).toNat) := by
  have g := h.1.depart.go h.station
  have w := (by decide +kernel : ∀d x,
    finish (target d x) (Fold.program true [])=.low ∧
    duration d x+elapsed (target d x) (Fold.program true [])=5836+34*(!(d ^^ x)).toNat) d x
  rw [w.1,w.2,List.length_nil,show distance (Fold.program true [])=6930 by decide,
    show port D 0-↑(6930:Nat)=Dock.port D-↑(5836:Nat) by unfold port;omega] at g
  exact g

theorem Loaded.last (h : Loaded z D d x []) :
    (∀i,i<Dock.port D → run z 5836 i=Dock.terminal D i) ∧
    run z 5836 (Dock.port D)=(!(d ^^ x)) := by
  have a := h.cross
  have e : ∀i,i<Dock.port D-↑(5836:Nat) → z i=terminal D i := by
    intro i l
    have w : i<port D 0-↑(distance (Fold.program true [])) := by
      rw [show distance (Fold.program true [])=6930 by decide]
      unfold port;omega
    rw [h.2 _ (by change i<port D 0;omega),west,untouched _ _ _ _ _ (.inl w)]
  refine ⟨Dock.restore e (fun i l => a.1 i (by omega)),?_⟩
  cases p : d ^^ x
  · obtain ⟨q,b,v⟩ := (a.1 5836 (by rw [p];decide)).small
    have g := b 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,frame,Int.sub_add_cancel] at g
    rw [g]
    exact (by decide : ∀q : Fin 4,eff q.val=pair (1288+5836) → q.val.testBit 0=true) q v
  have g := a.2.1 0 (by decide)
  rw [p,show 5836+34*(!true).toNat=5836 by rfl,Int.natCast_zero,Int.add_zero,
    frame,Int.sub_add_cancel] at g
  exact g

theorem Loaded.answer (h : Loaded z D d x u) :
    (∀i,i<Dock.port D → run z (steps u.length) i=Dock.terminal D i) ∧
    run z (steps u.length) (Dock.port D)=(!(parity d x u)) := by
  induction u generalizing z d x with
  | nil => exact h.last
  | cons y u ih =>
    have w := ih h.next
    rw [List.length_cons,show steps (u.length+1)=1776+steps u.length by unfold steps;omega,run_add]
    exact w

theorem Loaded.detect (h : Loaded z D d x u) {k : Nat} (e : steps u.length+k=D) (s : Nat) :
    detector.fires (run z s) ↔ s+k=Dock.date D ∧ parity d x u=true := by
  obtain ⟨g,b⟩ := h.answer
  rw [show steps u.length=D-k by omega] at g b
  rw [Sentry.reached (by omega : k≤D) g,b]
  simp

theorem fires (d x : Bool) (u : List Bool) (s : Nat) :
    detector.fires (run (row d x u) s) ↔ s=date u.length ∧ parity d x u=true :=
  (loaded (steps u.length) d x u).detect (k:=0) rfl s

theorem signal (d x : Bool) (u : List Bool) :
    detector.eventually (row d x u) ↔ parity d x u=true := by
  constructor
  · rintro ⟨t,h⟩;exact ((fires _ _ _ t).mp h).2
  exact fun h => ⟨_,(fires _ _ _ _).mpr ⟨rfl,h⟩⟩

end Rule30.Grid.Revisit.PhaseCounter.Xor
