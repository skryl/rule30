import Rule30.TrackSpoolSpindleAxleStationImpact

/-!
The cap leaves a prescribed number of moving memory digits intact at
every visit. The margin bound uses the row shape and requested depth
only. The family has no bound on that request, but each capped board
is guaranteed only the chosen depth. Visits are unbounded in time.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open Ruler (frame Engine)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
set_option maxHeartbeats 1250000
set_option maxRecDepth 5600

def margin (L k : Nat) := 20*(2^L*2^k)
def panel (x : Row) (T n t : Nat) (i : Int) := frame x (T+t) (i-point T n)
def Read (y : Row) (T n : Nat) (e : Engine) (i m : Nat) :=
  let t := e.meet (e.tap i)
  let p := panel y T n (e.spacing i*m+t)
  let q := panel y T n (e.spacing i*(m+1)+t)
  let a := e.fromSite i
  let b := e.fromSite (i+1)
  let bias := e.bias i t ^^ e.flag
  b<a ∧ a≤-1-↑i ∧ p a=(e.flag ^^ decide (m%2=1)) ∧ q b=(p b ^^ (bias ^^ p a))

variable {x : Row} {T n i k L : Nat} {b : Bool}

theorem preserve (g : Beats T) (x : Row) (t : Nat) (i : Int) (l : -(n:Int)≤i) :
    panel (instrument x T n) T n t i=frame (frame x T) t i := by
  have p := g.2
  rw [panel,instrument,frame,front (by unfold point cutoff;omega),
    seat,moved,←Ruler.add,frame]
  congr 1
  omega

theorem room (h : Launch (frame x T) 0 L b) (d : i≤k) :
    -(margin L k:Int) ≤ h.engine.fromSite i := by
  have s : h.engine.bound i=margin L i-15 := by
    simp [Engine.bound,Engine.available,Launch.engine,period,width,margin]
  have m : margin L i≤margin L k := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) d))
  have p : 0<margin L k := Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have e := h.engine.bounded i
  unfold Engine.fromSite Ruler.site
  omega

theorem memory (g : Beats T) (h : Launch (frame x T) 0 L b)
    (d : i<k) (l : margin L k≤n) (m : Nat) :
    Read (instrument x T n) T n h.engine i m := by
  have f := room h (Nat.le_of_lt d)
  have u := room (i:=i+1) h d
  have v := h.carry i m
  simp only [Int.zero_add] at v
  unfold Read
  dsimp only
  rw [preserve g x _ _ (by omega),preserve g x _ _ (by omega),preserve g x _ _ (by omega)]
  exact v

theorem simultaneous {P w : Word} {r a q : Nat} {D : Reel.Plan}
    (l : 2^r∣a) (o : Burst.odd a r=true) (g : P[q]?=some true)
    (depth : Nat) :
    let T := date P r D.width
    let L := width (edge P r D.width) (bound P w r D.width)
    let m := margin L depth
    let y := source P r D a m w
    let e := (launch (D:=D) (w:=w) l o g).engine
    Impact y (Reel.tick r q) (address P r D.width m q) (Tap.bit w a) ∧
      ∀i,i<depth → ∀v,Read y T m e i v := by
  refine ⟨cause l o g,?_⟩
  intro i d v
  exact memory (aligned P r D.width) (launch (D:=D) (w:=w) l o g) d (Nat.le_refl _) v

end Rule30.TrackSpool.Spindle.Axle.Station
