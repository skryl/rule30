import Rule30.PentaTollEastStrikeGridFifoCadencePeriod

/-! A second layout. Any sufficiently short finite word can be
mounted in front of the literal queue. The physical west is unchanged.
A longer odd multiple of its seven-slot return is used only as the
moving clock's search bound. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Overlay
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackChime.Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1300

def turns (u : Word) := 14*u.length+7
def mounted (P w u : Word) := (install gate 0 7).row (u++payload P w)

theorem cycle (u : Word) : Controller.Repeats gate 0 (turns u) := by
  unfold turns
  refine ⟨by omega,?_⟩
  intro i _
  rw [gate,gate,show (i+(14*u.length+7))%7=i%7 by omega]

theorem enough (P w u : Word) (l : u.length≤w.length) :
    2*(524288*turns u)≤(TrackUniform.gate P w).P := by
  rw [TrackUniform.period,TrackTriplet.ticks]
  have t : 2^24≤2^(192*P.length+284) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : u.length+1≤2^((TrackUniform.pack w).length+1) := by
    have h := (TrackUniform.size w).1
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  exact Nat.le_trans (by unfold turns;omega) (Nat.mul_le_mul b t)

theorem appears (P w u : Word) (j : Nat) (l : j<u.length) :
    mounted P w u (8+↑j)=u[j] := by
  rw [mounted,east fixed _ _ (by omega),show (8+(j:Int)-8).toNat=j by omega,
    List.getElem?_append_left l,List.getElem?_eq_getElem l]
  rfl

theorem sameWest (P w u : Word) (j : Int) (l : j<8) :
    mounted P w u j=image P w j := by
  rw [mounted,image,built fixed,built fixed,Controller.row,Controller.row]
  split <;> simp only [l,if_true]

theorem eastHalf (P w u : Word) (i : Int) (l : (↑(8+u.length:Nat):Int)≤i) :
    mounted P w u i=TrackUniform.row P w (i-↑(8+u.length:Nat)) := by
  rw [←show i-u.length-8=i-(↑(8+u.length:Nat):Int) by omega,
    ←contents _ _ _ (by omega),mounted,image,east fixed _ _ (by omega),
    east fixed _ _ (by omega),List.getElem?_append_right (by omega),
    show (i-8).toNat-u.length=(i-u.length-8).toNat by omega]

theorem cycling (u : Word) {x : Row} (h : Cadence.initial gate x) :
    TrackChime.Cycle.Active x (524288*turns u) := by
  have f := active h (cycle u) (by unfold turns;omega)
  rw [Nat.mul_zero,run] at f
  exact f

def packedBoard (P w u : Word) (l : u.length≤w.length) : Board P w where
  x := mounted P w u
  R := 524288*turns u
  d := 8+u.length
  pulse := cycling u (seed fixed (u++payload P w))
  short := enough P w u l
  width := by unfold turns;omega
  data := eastHalf P w u

theorem receiver (P w u : Word) (cut : Nat) :
    (∃t,cut≤t ∧ Plate.alarm.fires (run (mounted P w u) t)) ↔
      ∃k,k%14=5 ∧ pickup (mounted P w u) k=true :=
  selected (seed fixed _) cut

variable {P w : Word} {H : Prop}

theorem both (e : Track.Latch.Emitter P w H) (u : Word) (l : u.length≤w.length) (cut : Nat) :
    let a := packedBoard P w u l
    ((∃i,cut≤i ∧ Quarter.high a i) ↔ H) ∧
    ((∃t,cut≤t ∧ Plate.alarm.fires (run a.x t)) ↔ Quarter.heard a) :=
  by
    refine ⟨Quarter.detection _ e cut,?_⟩
    dsimp only [Quarter.heard,packedBoard]
    exact receiver P w u cut

/-- The extra extent still fits the future cone after this fixed shift
of the original delivery calendar. Neither tap is outside it. -/
def slot (a : Board P w) (k : Nat) :=
  14*((Quarter.tick a k+a.d)/3670016+1)+5

theorem route (a : Board P w) (e : Track.Latch.Emitter P w H) (k : Nat) :
    let dt := (↑(524288*slot a k+69108:Nat):Int)-Quarter.tick a k
    slot a k%14=5 ∧ 0<dt ∧ Quarter.pin a k 1-dt<168 ∧ 168<Quarter.pin a k 26+dt := by
  have := Quarter.site a e k
  have := a.width
  have := Quarter.separation a k
  have := Quarter.range a e k
  have := Quarter.large a k
  dsimp only [slot]
  omega

theorem ordered (a : Board P w) (e : Track.Latch.Emitter P w H) {i j : Nat} (l : i<j) :
    slot a i<slot a j := by
  have := (Quarter.ordered a e l).1
  unfold slot
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Overlay
