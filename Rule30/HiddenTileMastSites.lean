import Rule30.HiddenTileMastQueue
import Rule30.CompassQueueFlareRetryCommands

/-! The causal comparisons use the actual Queue addresses. Each
edit disables every positive parse at the corresponding launch,
then independently changes the persistent physical memory. -/
namespace Rule30.HiddenTile.Mast
open Rotor.Front.Pair.Compass.Queue
open Flare.Retry (second middle last secondAge finalAge)
open Flare.Retry.Anchor.Duet (Site located)

variable (r a b : Bool)

theorem firstTap : (launchClock r a b).tap 1=77 :=
  (launchClock r a b).locate ((upper r a b).higher 32) 1 (by
    rw [show (launchClock r a b).P=2 from rfl];cases a <;> cases b <;> decide)

theorem secondTap : (launchClock r a b).tap 4=45+↑(second a) :=
  (launchClock r a b).locate ((upper r a b).higher (second a)) 4 (by
    rw [show (launchClock r a b).P=2 from rfl];cases a <;> cases b <;> decide +kernel)

def offset (a : Bool) := if a then 18 else 14

theorem childTap : (launchClock r a true).tap 7=45+↑(offset a) :=
  (launchClock r a true).locate ((upper r a true).higher (offset a)) 7 (by
    rw [show (launchClock r a true).P=2 from rfl];cases a <;> decide +kernel)

theorem literal :
    start r a b ((launchClock r a b).tap 1)=a ∧ start r a b ((launchClock r a b).tap 4)=b := by
  rw [firstTap,secondTap]
  cases r <;> cases a <;> cases b <;> decide

theorem initialSite : Site (launchClock true true b) 0 0 0 77 := by
  refine located (q:=launchClock true true b) (n:=0) (j:=0) (w:=[b]) (t:=0) (r:=77) rfl rfl ?_
  rw [show 0+1=1 from rfl,firstTap]
  rfl

theorem writerSite :
    Site (launchClock r a true) (middle a) 3 (writing a) ↑(site a) := by
  refine located (q:=launchClock r a true) (n:=middle a) (j:=3) (w:=[]) (secondAge 0 a true) rfl ?_
  rw [show 3+1=4 from rfl,secondTap]
  cases a <;> rfl

theorem childSite : Site (launchClock r a true) (last a true) 6 (reading a) 849 := by
  refine located (q:=launchClock r a true) (n:=last a true) (j:=6) (w:=[]) (finalAge 0 a true) rfl ?_
  rw [show 6+1=7 from rfl,childTap]
  cases a <;> rfl

theorem causal :
    let x := start false a true
    let q := launchClock false a true
    detector.eventually x ∧
    Site q (middle a) 3 (writing a) ↑(site a) ∧
    ¬detector.eventually (Flare.Copy.flip (run x (writing a)) ↑(site a)) ∧
    Site q (last a true) 6 (reading a) 849 ∧
    ¬detector.eventually (Flare.Copy.flip (run x (reading a)) 849) :=
  ⟨(eventually false a true).mpr rfl,writerSite false a,(writer a).never,
    childSite false a,(child a).never⟩

end Rule30.HiddenTile.Mast
