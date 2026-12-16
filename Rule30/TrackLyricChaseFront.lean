import Rule30.TrackLyricChaseNeedle
import Rule30.TrackLyricChaseSnapshot
import Rule30.TrackLyricRays

/-! The single-sample test detects any discrepancy in the entire western
half against any quiet reference orbit. A finite seed with a leftmost one
necessarily triggers all three near-origin detectors arbitrarily late.
This includes all looping instances of the fixed universal Queue encoding. -/
namespace Rule30.TrackLyric.Chase
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1000000

variable {x y : Row} {S n : Nat} {a : Int}

/-- A finite observation budget suffices for every covered western cell. -/
theorem reconstruct (h : lit x S (n+4)) (g : lit y S (n+4)) :
    run x S (1-↑n)=run y S (1-↑n) := by
  apply Center.recover (i:=2)
  intro t u
  have b := five (x:=x) (t:=S+t) (fun s l r => h s (by omega) (by omega))
  have c := five (x:=y) (t:=S+t) (fun s l r => g s (by omega) (by omega))
  rw [←run_add,←run_add]
  exact ⟨b.2.trans c.2.symm,b.1.trans c.1.symm⟩

theorem detectsWest (quiet : ∀t,¬report y t) (cut : Nat) :
    (∃t,cut≤t ∧ report x t) ↔
    ∃t,cut≤t ∧ ∃j : Int,j≤2 ∧ run x t j≠run y t j := by
  constructor
  · rintro ⟨t,l,h⟩
    refine ⟨t,l,needle t,?_,?_⟩
    · unfold needle; split <;> (try split) <;> omega
    intro e
    exact quiet t (e.symm.trans h)
  rintro ⟨t,l,j,r,w⟩
  apply Classical.byContradiction
  intro miss
  have g (n : Nat) : lit x t n := by
    intro u a _
    cases e : run x u (needle u) with
    | false => exact False.elim (miss ⟨u,by omega,e⟩)
    | true => rfl
  have z (n : Nat) : lit y t n := by
    intro u _ _
    cases e : run y u (needle u) with
    | false => exact False.elim (quiet u e)
    | true => rfl
  apply w
  by_cases q : j=2
  · rw [q]
    exact (five (g 4)).2.trans (five (z 4)).2.symm
  have v := reconstruct (n:=(1-j).toNat) (g _) (z _)
  rwa [show (1:Int)-↑(1-j).toNat=j by omega] at v

theorem leftEdge (h : Center.Edge x a) (l : a≤S+12) :
    ∃t,S≤t ∧ (t:Int)≤2*↑S+12-a ∧ monitor x t := by
  let n := ((S:Int)+12-a).toNat
  have eq : (1:Int)-↑n=a-↑(S+11:Nat) := by unfold n;omega
  have d : run x S (1-↑n)≠run x (S+11) (1-↑n) := by
    rw [eq,(h.after (S+11)).1,(h.after S).2 _ (by omega)]
    decide
  obtain ⟨t,b,c,m⟩ := reach d
  exact ⟨t,b,by unfold n at c;omega,m⟩

theorem allQueue (p : CTS.Program) (w : List Bool) (cut : Nat) :
    let x := (Queue.code p).row w
    let stop := 2*cut+27+2*Queue.stamp p w
    (∃t,cut≤t ∧ t+11≤stop ∧ monitor x t) ∧
    (∃t,cut≤t ∧ t≤stop ∧ flash x t) ∧
    (∃t,cut≤t ∧ t≤stop ∧ report x t) := by
  have h : Center.Edge ((Queue.code p).row w) (Queue.start p w) := by
    refine ⟨Rays.edge p w,?_⟩
    intro i u
    rw [Queue.encoded,Queue.outside _ _ _ (.inl u)]
  obtain ⟨t,l,c,m⟩ := leftEdge (S:=cut) h (by unfold Queue.start;omega)
  unfold Queue.start at c
  obtain ⟨r,s,z,f⟩ := diagnose m
  obtain ⟨u,v,b,d⟩ := needleChange m
  exact ⟨⟨t,l,by omega,m⟩,⟨r,by omega,by omega,f⟩,⟨u,by omega,by omega,d⟩⟩

theorem repeatedFalse (m cut : Nat) :
    let p := Two.CM.example3
    let s : Two.CM.State := ⟨0,0,m⟩
    let x := Epoch.cm p s
    ¬Two.CM.Terminates p s ∧ (∃t,cut≤t ∧ monitor x t) ∧
    (∃t,cut≤t ∧ flash x t) ∧ (∃t,cut≤t ∧ report x t) := by
  obtain ⟨⟨t,a,_,h⟩,⟨r,b,_,f⟩,⟨s,c,_,q⟩⟩ :=
    allQueue Track.Latch.Fixed.program (Rays.tape m) cut
  exact ⟨fun e => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 m).mp e),
    ⟨t,a,h⟩,⟨r,b,f⟩,⟨s,c,q⟩⟩

end Rule30.TrackLyric.Chase
