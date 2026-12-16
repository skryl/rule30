import Rule30.CopperGuardBoundaryPhysical
import Rule30.CopperGuardShadowWall
/-!
On the quiet branch, every live head is east of the protected
seam. Even the same kind of counterfactual tap edit cannot ring
the station, regardless of which launch is chosen.
-/
namespace Rule30.Copper.GuardBoundary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (data records)
open GuardPier (Ready Flight)

open Track.Fixed (source)
open GuardPier (Alarm Sounds)
open GuardShadow (Wall)

theorem shelter {p : Program} {w : Word} {j : Nat} (h : live p w j) (i : Int) :
    Wall (slide (GuardPier.edit p w i j) (-i)) (distance p (age 0 w)+tick p w j) := by
  obtain ⟨g,b⟩ := clean p
  have d : Wall (run (stock p) (distance p (age 0 w)+tick p w j))
      (distance p (age 0 w)+tick p w j) := g.protected b _
  have a := GuardShadow.launch p w 0 j h
  rw [GuardPrompt.site] at a
  apply d.edit
  intro u l
  rw [slide,GuardPier.edit,Copper.flip,if_neg (by
      unfold GuardPier.pin GuardPier.place GuardPier.drift;omega),
      GuardPier.sourceRow,GuardPier.column]
  congr 1
  omega

theorem immune {p : Program} {w : Word} {j : Nat} (h : live p w j) {i : Int} (l : i≤0) :
    ¬Sounds p (GuardPier.edit p w i j) := by
  rintro ⟨t,m,_,e⟩
  have g := (shelter h i).silent i l (t-11)
  rw [inverse] at g
  have u : 11≤t := by unfold GuardPier.span at m;omega
  apply g
  intro d
  have z := congrArg Prod.fst d
  change run _ (t-11) 0=run _ (t-11+11) 0 at z
  rw [Nat.sub_add_cancel u] at z
  exact e z.symm

theorem quiet (x y : Nat) (l : x≤y) (j : Nat) :
    ¬Sounds source (Copper.flip (run (row x y) (atTime x y j))
      (GuardPier.pin source (tape x y) (position x y) j)) := by
  rw [installed]
  exact immune (p:=source) (w:=tape x y) (j:=j) (i:=position x y) ((escapes x y l).2.2.1 j) (close x y l)

end Rule30.Copper.GuardBoundary
