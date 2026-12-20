import Rule30.GridRevisitMajoritySignal

/-!
Normalize the output sites to −12 and 0. The shared prelude may last four ticks. For a late result, a public reference determines every cell needed to prepare the timing cutoff.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

variable {x z : Row} {m t : Nat}

def station (x : Row) := HiddenTile.Fir.view x (-785)
def delay (m : Nat) := 4+Post.start m
def due (m : Nat) := 4+Post.fire m

structure Ready (z x : Row) (m : Nat) : Prop where
  west : ∀i : Int,i≤ -40 → x i=z i
  early : ∀t : Nat,t<4 → Rule30.run x (t+12) (-785)=Rule30.run x t (-797)
  ready : At (Rule30.run x 4) 36 (14*m)

def reference (z : Row) (t : Nat) (i : Int) :=
  if t<4 then Rule30.run z t (-785+i)
  else Rule30.run (Stop.reference 36) (t-4) (-785+i)

theorem site (x : Row) (t : Nat) (i : Int) :
    Rule30.run (station x) t i=Rule30.run x t (-785+i) := by
  rw [station,HiddenTile.Fir.view_run,HiddenTile.Fir.view]

theorem Ready.track (a : Ready z x m) (l : t≤delay m) (i : Int) (q : i≤1) :
    Rule30.run (station x) t i=reference z t i := by
  rw [site,reference]
  split
  · exact Rule30.light_cone (fun _ _ _ => a.west _ (by omega))
  have b : Stop.Armed (Rule30.run x 4) 36 (56*m) := by
    rw [show 56*m=4*(14*m) by omega]
    exact ⟨a.ready.space,a.ready.stored,a.ready.tape⟩
  have h := Stop.waiting b (-785+i) (by omega) (t:=t-4)
    (by unfold Stop.start;unfold delay Post.start at *;omega)
  rw [←Rule30.run_add,show 4+(t-4)=t by omega] at h
  exact h

theorem Ready.arrives (a : Ready z x m) :
    Rule30.run (station x) (due m) (-12)=true ∧
    Rule30.run (station x) (due m+12) 0=false := by
  have h := pulse a.ready
  rw [←Rule30.run_add,←Rule30.run_add,←Nat.add_assoc] at h
  rw [site,site,due]
  exact h

theorem Ready.still (a : Ready z x m) (l : t<delay m) :
    Rule30.run (station x) (t+12) 0=Rule30.run (station x) t (-12) := by
  rw [site,site]
  by_cases k : t<4
  · exact a.early _ k
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4≤t)
  rw [Nat.add_assoc,Rule30.run_add,Rule30.run_add _ 4 j]
  exact prior a.ready (by unfold delay at l;omega)

theorem Ready.high (a : Ready z x m) {k : Nat} (l : k≤m) :
    Rule30.run (station x) (delay k) 0=true := by
  have d := Post.walk a.ready l
  have g := congrFun d.tape 749
  rw [drop,western,Ruler.frame,show -↑(36+Post.start k+749:Nat)+↑(Post.start k)=(-785:Int)
    by omega,←Rule30.run_add] at g
  rw [site,Int.add_zero,delay,g];decide +kernel

end Rule30.Grid.Revisit.Majority
