import Rule30.BobbinRelayRailFifteenBranchPickFlipTape
import Rule30.BobbinRelayRailFifteenBranchPickFlipBoot
import Rule30.BobbinRelayRailRecountOrigin

/-!
One initial bit determines the starting marker. At tick two
Rule 30 has complemented that bit and restored every other cell
to a common value. A separate intervention at that generated site
causes exactly the orbit of the corresponding alternative input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000

def supplied (f : Program) := fill cold (book f)
def seed (b : Bool) (f : Program) := source b (supplied f)
def origin (b : Bool) (f : Program) := init b (supplied f)
def trial (b : Bool) (f : Program) (v : Bool) :=
  Rec.trial (row (seed b f)) 2 (-26) v

theorem single (b v : Bool) (f : Program) :
    replace (seed b f) 28 (!v)=seed v f := sourceChange b v _

theorem launch (b : Bool) (f : Program) :
    atTime (seed b f) 2=origin b f := by
  rw [run_eq]
  exact generated b _

theorem cells (b : Bool) (f : Program) :
    row (seed b f) (-28)=(!b) ∧ run (row (seed b f)) 1 (-27)=(!b) ∧
    run (row (seed b f)) 1 (-28)=b ∧ run (row (seed b f)) 2 (-26)=b := by
  have u := generatedPair b (supplied f)
  rw [←run_eq] at u
  have r : atTime (seed b f) 2 28=b := by rw [launch];exact initPin _ _
  exact ⟨sourcePin _ _,u.1,u.2,r⟩

theorem change (b v : Bool) (f : Program) :
    trial b f v=run (row (seed v f)) 2 := by
  have e : Rec.edited (seed b f) 28 2 v=atTime (seed v f) 2 := by
    rw [Rec.edited,launch,launch]
    exact initChange _ _ _
  funext i
  have a := Rec.coordinate (seed b f) 28 2 v (i-2)
  rw [e,RingScan.saved,show i-2+↑(2 : Nat)=i by omega] at a
  exact a.symm

theorem only (b v : Bool) (f : Program) (i : Int) :
    trial b f v i≠run (row (seed b f)) 2 i ↔ i= -26 ∧ v≠b := by
  by_cases l : i= -26
  · subst i;simp [trial,Rec.trial,(cells b f).2.2.2]
  simp [trial,Rec.trial,l]

theorem copied (b v : Bool) (f : Program) (t : Nat) :
    run (trial b f v) t=run (row (seed v f)) (2+t) := by
  rw [change,run_add]

theorem booted (b : Bool) (f : Program) :
    At (passes (origin b f) 1) 44 (line b 0) ∧ drop (passes (origin b f) 1) 44=book f := by
  obtain ⟨a,w⟩ := head (boot b (supplied f))
  refine ⟨w,?_⟩
  change drop (scan (init b (supplied f))) 44=_
  rw [handover,a,Flip.tail,supplied,unpack]

variable {f : Program} {j k : Nat} {b : Bool}

theorem runAll (ok : valid f (b,0) j) :
    Running (passes (origin b f) (1+465*j)) 44 f (b,0) j := by
  rw [passes_add]
  exact runProgram (booted b f).1 (booted b f).2 ok

theorem commonExterior (pos : 0<k) (cycle : ∀ t≥j,f (t+k)=f t) :
    ∃ d p,0<p ∧ ∀ b,Repeats (seed b f) d p := by
  have r := exterior cycle
  have a : Repeats (supplied f) (4585*j+2) (4585*k) := by
    intro m l
    unfold supplied
    rw [fillWindow (x:=book f) (y:=book f) (n:=0) (by omega) (fun _ _ => rfl),
      fillWindow (x:=book f) (y:=book f) (n:=0) (by omega) (fun _ _ => rfl)]
    exact Rec.window _ 1 _ _ (by omega) (fun u _ e => r _ (by omega))
  have z : Rec.Ultimately (origin false f) :=
    ⟨_,_,show 0<4585*k by omega,joinRepeats a _ 44⟩
  obtain ⟨d,p,hp,s⟩ := Counter.Dispatch.Recount.Cycle.scanPeriod
    (Counter.Dispatch.Recount.Cycle.scanPeriod z)
  refine ⟨d+29,p,hp,fun b i l => ?_⟩
  rw [←single false b f,replace,replace,if_neg (by omega),if_neg (by omega)]
  exact s _ (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine
