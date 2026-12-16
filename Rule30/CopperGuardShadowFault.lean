import Rule30.CopperGuardShadowWall

/-!
No replacement east of an intact wall can restore the eleven-tick
heartbeat permanently at a sufficiently far eastern station.
-/
namespace Rule30.Copper.GuardShadow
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
open GuardPrompt (site ray basis)

open ForwardLoom.Echo (reading western)
variable {x : Row} {t : Nat}

theorem Wall.gap (h : Wall x t) (s : Nat) (d : (t+s)%11=0) :
    ¬∀i,-(↑width:Int)≤i → i≤↑width → Beat x s i := by
  intro f
  obtain ⟨a,b,l,r,e⟩ := duplicate x s
  apply (h.forever s).seam d
  intro i u v
  let k := (station b-i).toNat
  have w : station a<station b := by unfold station;omega
  have m : station b≤↑width := by unfold station width;omega
  have o : 15≤station a := by unfold station;omega
  have q : station b-↑k=i := by unfold k;omega
  have j : station a-↑k<6 := by unfold k;unfold station at *;omega
  have g := extend e w k (fun z _ _ => f z (by omega) (by omega))
  have c : run x s (station a-↑k)=run x s (station b-↑k) :=
    congrArg Prod.fst (g 0 (by decide))
  rw [(h.forever s).plate d _ j,q] at c
  rw [←c,medium,medium]
  exact same (by unfold station at *;omega)

theorem Wall.fault (h : Wall x t) {s : Nat} (d : (t+s)%11=0) (n : Nat) (l : width≤n) :
    ∃j≤n+width, heard (slide x (↑n)) (s+j) := by
  apply Classical.byContradiction
  intro e
  apply h.gap s d
  intro i a b
  let k := ((↑n:Int)-i).toNat
  have g := western (x:=x) (y:=x) (i:=n) (t:=s) (u:=s+11) (d:=k)
    (fun j r => by
      rw [show s+11+j=s+j+11 by omega]
      apply Classical.byContradiction
      intro f
      apply e
      refine ⟨j,by unfold k at r;omega,?_⟩
      rw [heard,reading,reading,slideRun,slideRun]
      simpa only [reading,slide,Int.zero_add,Int.add_comm (1:Int)] using f)
  rw [show (↑n:Int)-↑k=i by unfold k;omega] at g
  exact congrArg Prod.fst g

theorem Wall.repeated (h : Wall x t) (i : Int) (l : ↑width≤i) (v : Nat) :
    ∃j,v≤j ∧ j≤v+i.toNat+width+10 ∧ heard (slide x i) j := by
  let u := 10-(t+v+10)%11
  have d : (t+(v+u))%11=0 := by unfold u;omega
  obtain ⟨j,b,r⟩ := h.fault d i.toNat (by omega)
  rw [show (i.toNat:Int)=i by omega] at r
  exact ⟨_,by omega,by unfold u;omega,r⟩

end Rule30.Copper.GuardShadow
