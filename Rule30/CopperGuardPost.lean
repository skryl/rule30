import Rule30.DoubleRelayBobbinTrackPostResult
/-! A finite witness distinguishes a terminal Courier support
from an indefinitely moving one. The terminal sensor depends on
the payload at a date when the moving support masks that payload. -/
namespace Rule30.Copper.GuardPost
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 830000

open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Ready)

def sample (west : Row) (b : Bool) := initial west b (fun _ => false)

theorem terminal (b : Bool) : run (sample Sink.west b) 36669 (-1044)=b := by
  let x := view (sample Sink.west b) (-160)
  have e : source x 0 0=sample Sink.west b := by
    funext j
    unfold x
    rw [source,run,view,view,show -160+(160+↑(0:Nat)+j)=j by omega]
  have p : Sink.Launch x 0 b := by
    rw [Sink.Launch,e,prepare]
    exact startup ..
  have v := Sink.atSensor p 2 2115 (by decide)
  unfold x at v
  rw [HiddenTile.Fir.view_run,view] at v
  change run (sample Sink.west b) 36669 (-1044)=_ at v
  rw [v]
  cases b <;> decide +kernel

def trail := issue 131 (control 0)

theorem clearing (b : Bool) (j : Int) (l : j<0) :
    run (sample (control 0) b) 36402 (-1+j)=trail j := by
  let x := sample (control 0) b
  have s : Port x (control 0) b := startup ..
  have g : Port x (supplyRow (control 0)) b := ⟨s.1.trans (installed 0),s.2⟩
  have a := approach (y:=angled (Sequence.lay turns (control 0))) g
  have u := shift (y:=Sequence.lay turns (control 0)) a
  have r := TagRelay.Apex.returned (k:=9) (y:=trail) u
  have p := r.base j l
  rw [HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,←run_add,←run_add,view,view] at p
  change run x 36402 (-160+(159+j))=trail j at p
  rw [show -160+(159+j)= -1+j by omega] at p
  exact p

theorem moving :
    run (sample (control 0) false) 36669 (-1044)=
    run (sample (control 0) true) 36669 (-1044) := by
  rw [show 36669=36402+267 by decide,run_add,run_add]
  apply light_cone
  intro j _ p
  rw [show j= -1+(j+1) by omega,clearing _ _ (by omega),clearing _ _ (by omega)]

theorem distinct :
    ¬∀j : Int,-37713≤j → j<0 → Sink.west j=control 0 j := by
  intro h
  have f (b : Bool) : run (sample (control 0) b) 36669 (-1044)=b := by
    refine Eq.trans ?_ (terminal b)
    apply light_cone
    intro j l _
    rw [sample,sample,initial,initial]
    by_cases p : j<0
    · rw [if_pos p,if_pos p,h _ (by omega) p]
    rw [if_neg p,if_neg p]
  exact Bool.false_ne_true ((f false).symm.trans (moving.trans (f true)))

end Rule30.Copper.GuardPost
