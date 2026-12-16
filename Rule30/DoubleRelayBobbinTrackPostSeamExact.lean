import Rule30.DoubleRelayBobbinTrackPostSeamPanel

/-! Exact signed coordinate of the first receiver-specific bit.
One six-site comparison suffices, with no evaluation of the
infinite tape or of a large Rule 30 spacetime diagram. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Ready Nibble)
open Rotor.Front.Pair.Compass (stock)
open Ruler (frame)
set_option maxRecDepth 5000

theorem stockCut (j : Int) (l : -15558≤j) (r : j<0) :
    Sink.west j=control 0 j := by
  rw [installed 0 j r]
  apply Direct.agrees (n:=14916) _ 482 642 Gate.patch Gate.edges _ (by omega) r
  intro i a b
  rw [Stream.installed Sink.program 0 i b]
  change route reader 1319 _ i=route reader 1464 _ i
  apply load_same b
  intro t h _
  rw [Receiver.arm,Receiver.arm,if_neg (by change ¬t< -13607-2;omega),
    if_neg (by change ¬t< -14912-2;omega)]

variable {x z : Row} {v : Bool}

theorem panel (f : Port x Sink.west v) (g : Port z (control 0) v)
    (k : Nat) (h : k<6) :
    run x 15834 (270+↑k) ≠ run z 15834 (270+↑k) ↔ k=0 := by
  have s := approach (y:=Stream.tape Sink.program 0) f
  have c : Ready (view (run x 482) (-160))
      (issue 4 (Stream.tape Sink.program 1)) (Gate.branch v) :=
    ⟨s.base.trans (Stream.installed Sink.program 0),s.word⟩
  have e : Port z (Courier.load 0 (control 0)) v := ⟨g.1.trans (installed 0),g.2⟩
  have d := approach (y:=angled (Sequence.lay turns (control 0))) e
  have a := close (y:=Apex.supply (carry 4 (Stream.tape Sink.program 1))) c k h
  have b := farLane (y:=Apex.supply (carry 2 (Sequence.lay turns (control 0)))) d k h
  have pos (y : Row) : frame (Apex.start (view (run y 482) (-160))) 14690 (-13615+↑k)=
      run y 15834 (270+↑k) := by
    rw [frame,Apex.start,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,view,
      ←run_add,HiddenTile.Fir.view_run,view,←run_add]
    exact congrArg (run y 15834) (show (-160:Int)+(-645+(-13615+↑k+↑(14690:Nat)))=270+↑k by omega)
  rw [pos] at a b
  rw [a,b]
  exact six ⟨k,h⟩

theorem exactOffset : offset= -15564 := by
  have d : Rightmost (go 0) endless offset := by
    simpa only [seam, Int.natCast_zero, Int.mul_zero, Int.zero_add] using
      (show Rightmost (go 0) endless (seam 0+offset) from ⟨marked 0,after 0⟩)
  have u : offset < -15558 := by
    by_cases e : -15558≤offset
    · exact False.elim (split (stockCut offset e range.2))
    omega
  have h := d.after 15834
  have a := panel (x:=go 0) (z:=endless) (v:=false)
    (startup _ _ _) (startup _ _ _)
  have p : -15564≤offset := by
    by_cases f : offset < -15564
    · exact False.elim (((a 0 (by decide)).mpr rfl) (h.2 _ (by omega)))
    omega
  have w := a (offset+15564).toNat (by omega)
  rw [show (270:Int)+↑(offset+15564).toNat=offset+↑(15834:Nat) by omega] at w
  have := w.mp h.1
  omega

theorem positions (k : Nat) : Rightmost (go k) endless (-64361*↑k-15564) := by
  have h : Rightmost (go k) endless (seam k+offset) := ⟨marked k,after k⟩
  rwa [exactOffset, seam] at h

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
