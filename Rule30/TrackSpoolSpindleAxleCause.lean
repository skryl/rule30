import Rule30.TrackSpoolSpindleAxleBoard

/-!
Both the unmodified run and an edit of one accepted payload cell
arrive at the same time with all western stock intact. The edit also
preserves the eastern bound used for the clock.
-/
namespace Rule30.TrackSpool.Spindle.Axle
open Watch.Four.Rail.Fifo.Compact
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option maxHeartbeats 750000
set_option maxRecDepth 6000

def Launch (x : Row) (j : Int) (L : Nat) (b : Bool) :=
  Ready x j b ∧ Pulse.Blank x L

def Pair (x : Row) (P : Word) (r m L q : Nat) (b : Bool) :=
  let z := frame x (Reel.tick r q)
  let j := Reel.site (-8) r q
  z (j+6)=b ∧
    Launch (frame x (date P r m)) (edge P r m) L (!b) ∧
    ∀d : Bool,
      let y := Reel.change z j d
      y (j+6)=d ∧ (∀i,i≠j+6 → y i=z i) ∧
      Launch (frame y (date P r m-Reel.tick r q)) (edge P r m) L (!d)

variable {x : Row} {j : Int} {L i r q : Nat} {P v : Word} {b : Bool} {u : List Reel.Op}

theorem fire (h : Tap.Written x (Reel.site (-8) r P.length) b v u (balance r) suffix)
    (a : Pulse.Blank x L) :
    Launch (frame x (date (P++true::v) r u.length-Reel.tick r P.length))
      (edge (P++true::v) r u.length) L (!b) := by
  refine ⟨?_,Pulse.front a _⟩
  have p : date (P++true::v) r u.length-Reel.tick r P.length=
      Reel.remaining v.length+(Reel.date u.length+ticks (balance r)) := by
    unfold date Reel.tick Reel.advance Reel.remaining Reel.date
    rw [List.length_append,List.length_cons]
    omega
  have y : edge (P++true::v) r u.length=
      line (Reel.line (Reel.rest (Reel.site (-8) r P.length) v.length) u.length) (balance r) := by
    unfold edge line Reel.span Reel.site Reel.start Reel.rest Reel.line axis
    rw [List.length_append,List.length_cons]
    omega
  rw [p,Ruler.add,Ruler.add,y]
  exact send h.resume.finish.1 h.resume.finish.2

theorem branch (h : Tap.Lane x (-8) (P++true::v) i 0 r b u (balance r) suffix)
    (a : Pulse.Blank x L) (l : 2^r∣i) (o : Burst.odd i r=true) :
    Pair x (P++true::v) r u.length L P.length b := by
  have z := h.reach l o
  refine ⟨z.base.raw,?_,?_⟩
  · have g := fire z (Pulse.front a _)
    rw [←Ruler.add,Nat.add_sub_of_le (by
      unfold date Reel.tick Reel.advance Reel.date
      rw [List.length_append,List.length_cons]
      omega)] at g
    exact g
  intro d
  refine ⟨(z.edit d).base.raw,fun i e => by rw [Reel.change,HiddenTile.Cascade.set,if_neg e],
    fire (z.edit d) ?_⟩
  intro t e
  rw [Reel.change,HiddenTile.Cascade.set,if_neg (by unfold Reel.site Reel.start axis Reel.line;omega)]
  exact Pulse.front a _ _ e

theorem connection {D : Reel.Plan} {w : Word} (a : Nat) (l : 2^r∣a)
    (o : Burst.odd a r=true) (g : P[q]?=some true) :
    Pair (board P r D a w) P r D.width (bound P w r D.width) q (Tap.bit w a) := by
  have u := Reel.inside _ g
  have t : P=P.take q++true::P.drop (q+1) := by
    rw [←(Option.some.inj ((List.getElem?_eq_getElem u).symm.trans g)),
      ←List.drop_eq_getElem_cons u,List.take_append_drop]
  have e : q=(P.take q).length := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have y := western P r D a w
  have z := east P r D a w
  rw [t] at y z
  have f := branch y z l o
  rw [←t,←e,D.size] at f
  exact f

end Rule30.TrackSpool.Spindle.Axle
