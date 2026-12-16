import Rule30.DoubleRelayBobbinTrackPostSeamExact

/-! Both courier digits cause the same first departure from
the stationary reference column. This is an arrival pulse,
independent of the payload. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000
open HiddenTile.Holly.Home.Sixteen (Ready)
open TagRelay TagRelay.Apex
open TagRelay.Apex.Fixed (tone baseline)
set_option maxRecDepth 1750

def onward (x : Row) : Row := fun j =>
  if j<160 then Courier.control 0 (j-160) else x j

variable {x : Row} {b : Bool}

theorem altered (g : Sink.Launch x 0 b) :
    Port (view (onward x) 160) (Courier.control 0) b := by
  constructor
  · intro j l
    rw [view,onward,if_pos (by omega),show 160+j-160=j by omega]
  intro k u
  rw [view,onward,if_neg (by omega)]
  exact g.2 k u

theorem departure (g : Sink.Launch x 0 b) : Rightmost x (onward x) (-15404) := by
  have h : Port (view x 160) Sink.west b := g
  constructor
  · have a := split
    rw [exactOffset] at a
    have f := h.1 (-15564) (by decide)
    change x (-15404)=_ at f
    rw [onward,if_pos (by decide),f]
    exact a
  intro j l
  rw [onward]
  split
  next e =>
    have a := h.1 (j-160) (by omega)
    rw [view,show 160+(j-160)=j by omega] at a
    exact a.trans (suffix _ (by rw [exactOffset];omega) (by omega))
  rfl

theorem courierTone (g : Port (view x 160) (Courier.control 0) b)
    (t : Nat) (l : t≤15337) :
    run x (482+t) (-884)=baseline t := by
  have e : Port (view x 160) (Courier.load 0 (Courier.control 0)) b :=
    ⟨g.1.trans (installed 0),g.2⟩
  have h := approach (y:=angled (Sequence.lay turns (Courier.control 0))) e
  have z := Beacon.hears (r:=reader) (n:=1464)
    (y:=Apex.supply (carry 2 (Sequence.lay turns (Courier.control 0)))) (t:=t) h
    (by decide) l
  have n : Gate.branch b≠5 := by cases b <;> decide
  rw [tone,if_neg (fun p => n p.1),HiddenTile.Fir.view_run,view,←run_add,HiddenTile.Fir.view_run,view] at z
  exact z

theorem firstChange (g : Sink.Launch x 0 b) : FirstAt x (onward x) (-884) 14520 :=
  (departure g).firstAt (by decide)

theorem off : baseline 14038=false := by decide +kernel

theorem column (g : Sink.Launch x 0 b) (t : Nat) (l : t≤14038) :
    run x (482+t) (-884)=(baseline t ^^ decide (t=14038)) := by
  have h := firstChange g
  have p := courierTone (altered g) t (by omega)
  by_cases e : t=14038
  · subst t
    rw [h.flip,p,decide_eq_true rfl,Bool.xor_true]
  rw [h.before _ (by omega),p,decide_eq_false e,Bool.xor_false]

theorem pulse (g : Sink.Launch x 0 b) :
    run x 14520 (-884)=true ∧ run (onward x) 14520 (-884)=false := by
  have a := (courierTone (altered g) 14038 (by decide)).trans off
  exact ⟨(firstChange g).flip.trans (congrArg Bool.not a),a⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
