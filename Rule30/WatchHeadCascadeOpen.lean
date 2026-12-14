import Rule30.WatchHeadCascadeInput

/-!
One newly written B bit launches the comparison in the equality
case. On every branch the entire next lower receiver is the same.
At the first meeting both of its amounts can already be decoded.
-/
namespace Rule30.HeadCascade.Input
open HeadCompare (near)
open HeadBalances (Form)
open Preload (Before rewind)
open PhaseReader (atSite)

variable (c : Input)

def corner := c.source+17+2*↑c.time

theorem sending : Flight (run c.seed 512) c.source false c.delay c.x := by
  have p := c.positions
  constructor
  · intro i hi
    rw [c.ready _ (by omega) (by omega),aim,if_neg (by omega),
      show (c.source+↑i-c.source).toNat=i by omega]
  intro i l g
  change i<c.corner at g
  unfold corner at g
  by_cases e : i<c.edge
  · rw [c.ready _ (by omega) e,aim,if_neg (by omega),short _ _ (by omega)]
  obtain ⟨_,_,_,a,b⟩ := (Form.port c.active).read
  have pos : c.edge=c.counts.now.right-17 := rfl
  rcases (show i=c.counts.now.right+(-16) ∨ i=c.counts.now.right+(-17) by omega) with u|u
  · rw [u];exact a
  rw [u];exact b

theorem address : run c.seed 512 c.corner=c.counts.equal := by
  have p := c.positions
  by_cases e : c.gap=0
  · have a := (Form.port c.active).read.2.2.1
    have pos : c.edge=c.counts.now.right-17 := rfl
    rw [show c.corner=c.counts.now.right+(-15) by unfold corner;omega]
    rw [atSite] at a
    rw [a]
    simp [HeadBalances.Counts.bits,HeadCompare.Case.now,HeadCompare.Case.equal,
      HeadCompare.Case.a,HeadCompare.Case.b,counts,HeadSplit.odd,e]
  have d := duration false c.delay
  change 22≤c.time at d
  rw [c.ready _ (by unfold corner;omega) (by unfold corner;omega),aim,
    if_neg (by unfold corner;omega),short _ _ (by unfold corner;omega)]
  simp [counts,HeadCompare.Case.equal,e]

theorem preload : Before (run c.seed 512) c.source c.width c.receiver := by
  intro i hi
  unfold width at hi
  have p := c.positions
  rw [c.ready _ (by omega) (by omega),aim,if_pos (by omega),
    show (c.source-1-(c.source-1-↑i)).toNat=i by omega]

theorem pass {v : Row} {r : Bool} (h : Flight v c.source false c.delay c.x)
    (p : v c.corner=r) (b : Before v c.source c.width c.receiver) :
    Opened (run v c.time) 1024 c.u c.d c.x c.k r := by
  have a : c.source+↑(flight false c.delay)=right 1024 c.u-11 := by
    unfold source gateSite time;omega
  have g := h.arrive p
  rw [a] at g
  refine ⟨g,?_⟩
  have q : Packet.Has v c.source (2*c.time) (block false c.x) := by
    intro i hi
    exact h.channel i (by unfold time at hi;omega)
  have k := wind b q
  change Before (run v c.time) (c.source+↑(flight false c.delay)) c.width
    (rewind (near c.x false true) 11 c.lower) at k
  rw [a] at k
  have t := g.preload k
  rw [Int.sub_add_cancel] at t
  have range (i : Int) (lo : left 1024 c.d-17≤i) (hi : i<right 1024 c.u) :
      run (run v c.time) 11 i=(block true c.k).testBit (i-(left 1024 c.d-17)).toNat := by
    have z := t (right 1024 c.u-1-i).toNat (by unfold width bottom source gateSite;omega)
    rw [lower,show right 1024 c.u-1-↑(right 1024 c.u-1-i).toNat=i by omega] at z
    exact z
  have g₁ := duration true c.d
  have g₂ := duration true c.u
  have gap : left 1024 c.d<right 1024 c.u := by unfold left right;omega
  refine ⟨c.ordered,?_,?_⟩
  · intro i hi
    rw [range _ (by omega) (by omega),show
      (left 1024 c.d-17+↑i-(left 1024 c.d-17)).toNat=i by omega]
  intro i lo hi
  rw [range _ (by omega) hi,short _ _ (by omega)]

theorem opened :
    Opened (run c.seed c.beginTime) 1024 c.u c.d c.x c.k c.counts.equal := by
  rw [beginTime,run_add]
  exact c.pass c.sending c.address c.preload

theorem edited (tie : c.gap=0) (p : Bool) :
    let v := HeadSplit.put (run c.seed 512) (c.counts.now.right-15) p
    Opened (run v c.time) 1024 c.u c.d c.x c.k p := by
  have a := c.positions
  have pos : c.edge=c.counts.now.right-17 := rfl
  have eq : c.corner=c.counts.now.right-15 := by unfold corner;omega
  have d := duration false c.delay
  change 22≤c.time at d
  dsimp only
  apply c.pass
  · constructor
    · intro i hi
      rw [HeadSplit.put,if_neg (by unfold corner at eq;omega),c.sending.start _ hi]
    intro i l g
    rw [HeadSplit.put,if_neg (by change i<c.corner at g;omega)]
    exact c.sending.blank _ l g
  · rw [HeadSplit.put,if_pos eq]
  intro i hi
  rw [HeadSplit.put,if_neg (by unfold corner at eq;omega),c.preload _ hi]

end Rule30.HeadCascade.Input
