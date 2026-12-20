import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactTapProjection

/-!
The accepted cell at any true payload position drives the subsequent
queue. The unaltered orbit and the counterfactual one-site edit have
the same launch date and the same read schedule at every future step.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
open Ruler (frame)
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

def date (P : Word) (r m : Nat) := 14*r+24*(P.length+1)+24*m+11
def edge (P : Word) (r m : Nat) : Int := -8-↑(Reel.span P r m)-21
def Trace (x : Row) (t : Nat) (j : Int) (n : Nat) (b : Bool) :=
  ∀k i,i≤n →
    let y := frame x (t+(duration n*k+14*i))
    let z := j-↑(shift n*k:Nat)-↑(24*i:Nat)
    Live y z n i (orbit (code b) k) ∧ (empty y z ↔ b=false ∧ 2≤k)
def Branch (x : Row) (P : Word) (r m n q : Nat) (b : Bool) :=
  let z := frame x (Reel.tick r q)
  let j := Reel.site (-8) r q
  z (j+6)=b ∧
    Trace x (date P r m) (edge P r m) n b ∧
    ∀d : Bool,
      let y := Reel.change z j d
      y (j+6)=d ∧ (∀i,i≠j+6 → y i=z i) ∧
      Trace y (date P r m-Reel.tick r q) (edge P r m) n d

variable {x : Row} {j : Int} {t i r n q : Nat} {P v : Word} {b : Bool} {u : List Reel.Op}

theorem trace (h : Live (frame x t) j n 0 (code b)) : Trace x t j n b := by
  intro k i l
  dsimp only
  rw [Ruler.add]
  have g := h.pass k i l
  exact ⟨g,g.1.read.2.2.2.trans (silent _ _)⟩

theorem fire (h : Written x (Reel.site (-8) r P.length) b v u n) :
    Live (frame x (date (P++true::v) r u.length-Reel.tick r P.length))
      (edge (P++true::v) r u.length) n 0 (code b) := by
  have p : date (P++true::v) r u.length-Reel.tick r P.length=
      Reel.remaining v.length+(Reel.date u.length+11) := by
    unfold date Reel.tick Reel.advance Reel.remaining Reel.date
    rw [List.length_append,List.length_cons]
    omega
  have y : edge (P++true::v) r u.length=
      Reel.line (Reel.rest (Reel.site (-8) r P.length) v.length) u.length-21 := by
    unfold edge Reel.span Reel.site Reel.start Reel.rest Reel.line axis
    rw [List.length_append,List.length_cons]
    omega
  rw [p,Ruler.add,y]
  exact h.resume.live

theorem branch (h : Lane x (-8) (P++true::v) i 0 r b u n) (l : 2^r∣i)
    (o : Burst.odd i r=true) :
    Branch x (P++true::v) r u.length n P.length b := by
  have z := h.reach l o
  refine ⟨z.base.raw,trace ?_,?_⟩
  · have g := fire z
    rw [←Ruler.add,Nat.add_sub_of_le (by
      unfold date Reel.tick Reel.advance Reel.date
      rw [List.length_append,List.length_cons]
      omega)] at g
    exact g
  intro d
  exact ⟨(z.edit d).base.raw,fun r e => by rw [Reel.change,HiddenTile.Cascade.set,if_neg e],
    trace (fire (z.edit d))⟩

theorem connection {D : Reel.Plan} {w : Word} (a : Nat) (l : 2^r∣a)
    (o : Burst.odd a r=true) (g : P[q]?=some true) :
    Branch (board P r D a n w) P r D.width n q (bit w a) := by
  have u := Reel.inside _ g
  have t : P=P.take q++true::P.drop (q+1) := by
    rw [←(Option.some.inj ((List.getElem?_eq_getElem u).symm.trans g)),
      ←List.drop_eq_getElem_cons u,List.take_append_drop]
  have e : q=(P.take q).length := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have y := western P r D a n w
  rw [t] at y
  have f := branch y l o
  rw [←t,←e,D.size] at f
  exact f

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
