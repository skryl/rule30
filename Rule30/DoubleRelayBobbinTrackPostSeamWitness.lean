import Rule30.TrackChimeCourierSink

/-! After one complete receiver command, a sample distinguishes
the stationary receiver from the unbounded courier. The input
aperture can be the same in both tests. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000
open TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Ready)

theorem listen {x : Row} (g : Port x Sink.west false) : run x 18958 (-1044)=true := by
  have r := approach (y:=Stream.tape Sink.program 0) g
  have h := Stream.resume r 1
  rw [(Sink.clock false 1).1,(Sink.clock false 1).2] at h
  have c : Ready (run (view (run x 482) (-160)) (17036*1))
      (issue 4 (Stream.tape Sink.program 2)) (Sink.state false 1) :=
    ⟨h.base.trans (Stream.installed Sink.program 1),h.word⟩
  have z := Beacon.hears (r:=reader) (n:=distance 4)
    (y:=supply (carry 4 (Stream.tape Sink.program 2))) (t:=1440) c (far 4) (by decide)
  rw [←run_add,HiddenTile.Fir.view_run,←run_add,view] at z
  exact z.trans (by decide +kernel)

theorem pass {x : Row} (g : Port x (control 0) false) : run x 18958 (-1044)=false := by
  have h : Port x (load 0 (control 0)) false := ⟨g.1.trans (installed 0),g.2⟩
  have r := approach (y:=angled (Sequence.lay turns (control 0))) h
  have s := Courier.shift (y:=Sequence.lay turns (control 0)) r
  have c := Beacon.installedBlank (r:=reader) (n:=distance 9)
    (y:=supply (carry 9 (Sequence.lay [command 131] (control 0)))) s
    (-1043) (by decide) (by decide)
  rw [HiddenTile.Fir.view_run,←run_add,HiddenTile.Fir.view_run,←run_add,view,view] at c
  exact c

theorem differs : ¬∀j : Int,-20002≤j → j<0 → Sink.west j=control 0 j := by
  intro e
  let z := fun _ : Int => false
  have h : run (initial Sink.west false z) 18958 (-1044)=
      run (initial (control 0) false z) 18958 (-1044) := by
    apply light_cone
    intro j l _
    rw [initial,initial]
    split
    · exact e j (by omega) (by omega)
    rfl
  rw [listen (startup _ _ _),pass (startup _ _ _)] at h
  contradiction

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
