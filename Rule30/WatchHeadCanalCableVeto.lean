import Rule30.WatchHeadCanalCableTrace

/-! The marked cell causes the stationary report. The same test
can be applied at any point in transit by comparison to the ambient
wire. The full eastern side may be changed every tick. -/
namespace Rule30.SparseTag.Tide.Fixed
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open ForwardLoom.Scale (detector)

variable (xs : Bits) (n : Nat) (b : Bool)

def flying (t : Nat) := run (start xs n b) t
def cell (xs : Bits) (n t : Nat) := Cable.site (station (size xs.length n)) t
def interrupt (t : Nat) := flipCell (flying xs n b t) (cell xs n t)

theorem coast (t : Nat) (e : time xs n≤t) (h : t≤(station (size xs.length n)).ticks) :
    Cable.Fresh (station (size xs.length n)) (flying xs n b t) t := by
  intro i hi
  refine Cable.agreement _ (sender xs n b).ready (fits xs n) t i ?_
  change i≤Cable.anchor (station (size xs.length n))+Cable.cut (time xs n) t
  unfold Cable.anchor Cable.cut
  unfold Cable.site at hi
  omega

theorem journey (t : Nat) (e : time xs n≤t) (h : t≤(station (size xs.length n)).ticks) :
    (flying xs n b t (cell xs n t) ^^ Carrier.ray Cable.cold t 1)=b := by
  let s := station (size xs.length n)
  change (run (Cable.join s (sender xs n b).packet) t (Cable.site s t) ^^ _)=_
  have a : t≤s.ticks := h
  rw [Cable.position s _ a,Cable.carries _ _ _ _
    (by unfold Cable.anchor Cable.port ForwardLoom.Balance.Station.ray;omega),
    show Cable.anchor s+Cable.port t-Cable.anchor s=Cable.port t by omega]
  exact carried xs n b t e

theorem flight (t : Nat) (e : time xs n≤t) (h : t≤(station (size xs.length n)).ticks)
    {x : Row} (a : ∀i<cell xs n t,x i=flying xs n b t i) :
    detector.eventually x ↔ x (cell xs n t)≠Carrier.ray Cable.cold t 1 :=
  Cable.triggered _ h (fun i l => (a i l).trans (coast xs n b t e h i l))

theorem single (t : Nat) (i : Int) :
    interrupt xs n b t i≠flying xs n b t i ↔ i=cell xs n t := by
  by_cases h : i=cell xs n t <;> simp [interrupt,flipCell,trial,h]

theorem reversal (t : Nat) (e : time xs n≤t) (h : t≤(station (size xs.length n)).ticks) :
    detector.eventually (interrupt xs n b t) ↔ b=false := by
  have a : ∀i<cell xs n t,interrupt xs n b t i=flying xs n b t i := by
    intro i l
    rw [interrupt,flipCell,trial,if_neg (by omega)]
  rw [flight xs n b t e h a,interrupt,flipCell,trial,if_pos rfl]
  have l (x y : Bool) : (!x)≠y ↔ (x ^^ y)=false := by cases x <;> cases y <;> decide
  rw [l,journey xs n b t e h]

theorem intervention :
    let q := clock xs n b
    detector.eventually (Fork.cut q (address xs.length n+1) (time xs n)) ↔ b=false := by
  dsimp only
  rw [Fork.cut,location,actual]
  have a := fits xs n
  exact reversal xs n b _ (Nat.le_refl _) (by omega)

theorem erased :
    let q := clock xs n true
    ¬q.Mark program.size 3 (Fork.viewed q (address xs.length n+1) (time xs n) 0) :=
  Fork.noMark (c:=clock xs n true) (n:=age xs n) (j:=address xs.length n)
    (v:=[false,false,false]++stream (Depth.arm ((3*Ratio.half n+1)/2) false++
      Depth.group ((Ratio.half n+1)/2))) (positiveRank xs n)
    (Fork.contrast (t:=time xs n) (d:=0) (m:=age xs n) rfl) _ _

theorem robust {y : Nat → Row}
    (h : ∀i<mouth xs n,y 0 i=flying xs n b (time xs n) i)
    (q : Sluice.Front y (mouth xs n) (travel xs n)) :
    (∀u≤travel xs n,¬detector.fires (y u)) ∧
    ∀u,detector.fires (run (y (travel xs n)) u) ↔
      u=Sluice.residual (height (size xs.length n)) ∧ y 0 (mouth xs n)=true := by
  have g := Cable.detects (height (size xs.length n)) (y:=y)
    (Nat.le_of_lt (window xs n).2)
    (fun i l => (h i l).trans (prepared xs n b i l)) q
  rw [Cable.normal (alignedTime xs n),Cable.quiet] at g
  exact ⟨g.1,fun u => (g.2 u).trans (and_congr_right fun _ => by simp [mouth,Sluice.port,Cable.site])⟩

end Rule30.SparseTag.Tide.Fixed
