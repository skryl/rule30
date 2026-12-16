import Rule30.DoubleRelayBobbinTrackPostCueCover

/-! At any pair of launch epochs with the same continuing
control and delivered bit, the two entire western traces agree
through a full hop. Either port can be masked. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Cue
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 1800

def Fed (x : Row) (v : Bool) :=
  ∃u b : Bool,(u && b)=v ∧ Mask.Pin x (Courier.control 0) u b

def gate (x : Row) := view (run x 482) (-160)

variable {x y w : Row} {i : Nibble} {v : Bool} {t k : Nat} {j : Int}

theorem ordinary (h : Port x (Courier.control 0) v) : Fed x v := by
  obtain ⟨a,b,c,d,e⟩ := window h
  exact ⟨true,v,by simp,⟨h.1,a,b,c,d,e⟩⟩

theorem dispatch (h : Fed x v) : Pure.Dispatch 0 x v := by
  obtain ⟨u,b,rfl,g⟩ := h
  exact Pure.gated g

theorem gateOpen (h : Fed x v) :
    Armed (gate x) (angled (Sequence.lay turns (Courier.control 0))) (Gate.branch v) := by
  obtain ⟨u,b,rfl,g⟩ := h
  have e : Packet.Has x 0 2 2 := by
    intro k l
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact g.one.symm
    exact g.two.symm
  have p := Gate.contact (y:=angled (Sequence.lay turns (Courier.control 0)))
    (LeftEq.trans g.left (installed 0)) e
  rw [Gate.read,g.tag,g.four,g.bit,
    show Eye.logic u false b=(u && b) by cases u <;> cases b <;> rfl] at p
  exact p

theorem legs (a : Armed x (Sequence.lay turns w) i)
    (b : Armed y (Sequence.lay turns w) i) (l : t≤45424) (r : j≤ -1000) :
    run x t j=run y t j := by
  change Armed x (issue 9 (issue 131 w)) i at a
  change Armed y (issue 9 (issue 131 w)) i at b
  by_cases h : t≤17466
  · exact shell a b (by decide) h r
  have e := shell (returned a) (returned b) (by decide)
    (t:=t-17466) (by change _≤27958;omega) r
  rwa [←run_add,←run_add,show Apex.period 9+(t-17466)=t by change 17466+_=t;omega] at e

theorem windowTrace (a : Armed x (angled (Sequence.lay turns w)) i)
    (b : Armed y (angled (Sequence.lay turns w)) i)
    (l : t≤63878) (r : j≤ -884) :
    run x t j=run y t j := by
  by_cases h : t≤18454
  · exact cycle (k:=2) (n:=1464) (w:=Sequence.lay turns w) a b (by decide)
      h (by omega) (by omega) (by omega)
  have e := legs (Courier.shift (y:=Sequence.lay turns w) a)
    (Courier.shift (y:=Sequence.lay turns w) b)
    (t:=t-18454) (by omega) (j:=j-159) (by omega)
  rwa [HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,view,view,
    show (159:Int)+(j-159)=j by omega,←run_add,←run_add,
    show 18454+(t-18454)=t by omega] at e

theorem hop (a : Fed x v) (b : Fed y v)
    (l : t≤64360) (r : j≤ -1044) :
    run x t j=run y t j := by
  by_cases h : t<482
  · exact light_cone fun i _ f =>
      ((dispatch a).left i (by omega)).trans ((dispatch b).left i (by omega)).symm
  have e := windowTrace (gateOpen a) (gateOpen b)
    (t:=t-482) (by omega) (j:=j+160) (by omega)
  rwa [gate,gate,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,view,view,
    show (-160:Int)+(j+160)=j by omega,←run_add,←run_add,
    show 482+(t-482)=t by omega] at e

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
