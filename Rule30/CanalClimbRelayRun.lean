import Rule30.CanalClimbRelayBoard

namespace Rule30.CanalClimb.Relay
open ForwardLoom.Braid ForwardLoom.Braid.Relay
open Rule30.Plan.Packed (pack pack_lt pack_bit join)
open Packet (Has evolve)

open Coupler.Climb
set_option maxRecDepth 3000
open QueueVeto.Contact
variable (p : Program) (m : Nat) (c d b : Bool) (e : Row)

theorem transfer (u : Nat) (i : Int) (h : cut (rounds m)+u≤i) :
    run (board p m c d b e) u (start m+i)=run (p.seed d b e) u i := by
  rw [eastern _ _ _ _ _ _ _ _ (by have := frameEq m;omega),raw,view_run,view,
      show -start m+(start m+i)=i by omega]

/-- The physical register, incoming pin, cleared latch, readout and
next saved value at every programmed round, including the final read. -/
theorem trace (j : Nat) (l : j≤rounds m) :
    let x := board p m c d b e
    run x (29*j) (start m+(site j+13))=p.memory d b j ∧
    run x (29*j) (start m+site j)=p.pin b j ∧
    run x (29*j) (start m+(site j+8))=false ∧
    run x (29*j+17) (start m+(site j+2))=p.memory d b (j+1) ∧
    (j<rounds m → run x (29*j+29) (start m+(site j-3))=p.memory d b (j+1)) := by
  obtain ⟨a,f,g,h,z⟩ := p.observe d b e j
  dsimp only
  refine ⟨?_,?_,?_,?_,fun r => ?_⟩
  · exact (transfer p m c d b e _ _ (by unfold cut site;omega)).trans a
  · exact (transfer p m c d b e _ _ (by unfold cut site;omega)).trans f
  · exact (transfer p m c d b e _ _ (by unfold cut site;omega)).trans g
  · exact (transfer p m c d b e _ _ (by unfold cut site;omega)).trans h
  · exact (transfer p m c d b e _ _ (by unfold cut site;omega)).trans z

theorem output :
    sample (board p m c d b e) 0 (cycles m)=p.memory d b (rounds m+1) := by
  have h := (trace p m c d b e (rounds m) (by omega)).2.2.2.1
  rw [clock,show start m+(site (rounds m)+2)=port m by unfold start site;omega] at h
  exact h

theorem pins :
    board p m c d b e (start m)=b ∧ board p m c d b e (start m+13)=d := by
  obtain ⟨a,f,_⟩ := trace p m c d b e 0 (by omega)
  simp only [site,Int.natCast_zero,Int.mul_zero,Int.zero_add,Int.add_zero,Nat.mul_zero,
    run,ForwardLoom.Braid.Relay.Plan.pin,ForwardLoom.Braid.Relay.Plan.memory] at a f
  exact ⟨f,a⟩

theorem uniform (d' b' : Bool) (e' : Row) (i : Int)
    (l : i<start m+15) (h : i≠start m) (k : i≠start m+13) :
    board p m c d b e i=board p m c d' b' e' i := by
  unfold board raw view ForwardLoom.Braid.Relay.Plan.seed
  by_cases a : i<splitAt m
  · rw [if_pos a,if_pos a]
  rw [if_neg a,if_neg a]
  by_cases z : -start m+i<0
  · rw [if_pos z,if_pos z]
  rw [if_neg z,if_neg z,if_pos (by omega),if_pos (by omega)]
  have g : ∀ a f v w : Bool,∀ j : Fin 15,j.val≠0 → j.val≠13 →
      (stored a f).testBit j.val=(stored v w).testBit j.val := by decide +kernel
  exact g d b d' b' ⟨(-start m+i).toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)

theorem continuation (i : Int) (h : 15≤i) : board p m c d b e (start m+i)=e i := by
  have g := frameEq m
  unfold cut at g
  rw [board,if_neg (by omega),raw,view,show -start m+(start m+i)=i by omega,
    ForwardLoom.Braid.Relay.Plan.seed,if_neg (by omega),if_neg (by omega)]

end Rule30.CanalClimb.Relay
