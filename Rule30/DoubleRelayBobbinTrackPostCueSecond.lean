import Rule30.DoubleRelayBobbinTrackPostCueFringe

/-! Transfer the eight-site comparison on the first receiver
to the second tick of the actual vertical disagreement.
This still works for either payload and arbitrary eastern data. -/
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
open Rotor.Front.Pair.Compass (stock)

def released (x : Row) := Apex.start (run x 482)
def waiting (y : Row) (b : Bool) := Port (view y 160) (Courier.control 0) b

variable {x y : Row} {b : Bool}

theorem launchAt (x : Row) (j : Int) :
    released x j=run x 1144 (-645+j) := by
  rw [released,Apex.start,view,←run_add]

theorem moved (d : Rightmost x y (-15404)) : Rightmost (released x) (released y) (-13615) := by
  have v := d.after 1144
  constructor
  · rw [launchAt,launchAt]
    exact v.1
  intro j r
  rw [launchAt,launchAt]
  exact v.2 _ (by omega)

theorem aligned (w : waiting y b) :
    Armed (run y 482) (angled (Sequence.lay turns (Courier.control 0))) (Gate.branch b) := by
  have a : Port (view y 160) (Courier.load 0 (Courier.control 0)) b :=
    ⟨w.1.trans (installed 0),w.2⟩
  have s := approach (y:=angled (Sequence.lay turns (Courier.control 0))) a
  have f : view (run (view y 160) 482) (-160)=run y 482 := by
    funext j
    rw [HiddenTile.Fir.view_run,view,view,show (160:Int)+(-160+j)=j by omega]
  rwa [f] at s

theorem escort (w : waiting y b) (j : Int) (s : Nat)
    (l : s≤14690) (r : -13618≤j) (u : j≤ -13614) :
    Ruler.frame (released y) s j=stock (90+s) j := by
  have c := routed (r:=reader) (n:=1464)
    (y:=Apex.supply (carry 2 (Sequence.lay turns (Courier.control 0)))) (aligned w) (by decide)
  have f : Corridor (released y) 1320 (Gate.branch b) :=
    ⟨by decide,fun _ i h => c.2.1 _ (Int.le_trans (by decide) i) h,c.2.2⟩
  exact f.sent.early (by change s<14700+_;omega)
    (by change -13616-2≤j;omega)
    (by cases b
        · change j< -13616+2*↑(12:Nat);omega
        · change j< -13616+2*↑(10:Nat);omega)

theorem edge (g : Sink.Launch x 0 b) :
    Ruler.frame (released x) 14690 (-13616)=true := by
  have h := Sink.landed g
  have c : Armed (run x 482) (issue 4 (Stream.tape Sink.program 1)) (Gate.branch b) :=
    ⟨h.base.trans (Stream.installed Sink.program 0),h.word⟩
  have a := (Apex.launch (y:=reader.arm plan Apex.west 1319
    (Apex.supply (carry 4 (Stream.tape Sink.program 1)))) c).1
  have f := Receiver.install (routed (n:=1319) (r:=reader) (y:=Apex.supply (carry 4 (Stream.tape Sink.program 1))) c (by decide)).sent a (by decide) 1652 (by decide)
  rw [Transit.Plan.port,view,Receiver.panel,if_neg (by decide)] at f
  exact f.trans (by decide +kernel)

theorem second (g : Sink.Launch x 0 b) (w : waiting y b) (d : Rightmost x y (-15404)) :
    run x 14521 (-884)≠run y 14521 (-884) := by
  have m := same (moved d) (fun s l => escort w _ s (by omega) (by decide) (by decide))
    13 (by decide)
  change diff (released x) (released y) 14690=_ at m
  rw [diff,edge g,escort w _ _ (by decide) (by decide) (by decide)] at m
  have z : stock (90+14690) (-13616)=false := by decide +kernel
  rw [z,diff,Ruler.frame,Ruler.frame,released,released,Apex.start,Apex.start,
    HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,view,view,←run_add,←run_add,
    ←run_add,←run_add] at m
  change (true ^^ false)=(run x 14521 (-884) ^^ run y 14521 (-884)) at m
  intro e;rw [e,Bool.xor_self] at m;contradiction

theorem neighbor (w : waiting y b) :
    run y 14520 (-885)=true ∧ run y 14521 (-885)=false := by
  have a := escort w (-13616) 13376 (by decide) (by decide) (by decide)
  have c := escort w (-13617) 13377 (by decide) (by decide) (by decide)
  rw [Ruler.frame,released,Apex.start,HiddenTile.Fir.view_run,view,←run_add,←run_add] at a c
  exact ⟨a.trans (by decide +kernel),c.trans (by decide +kernel)⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
