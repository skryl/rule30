import Rule30.DoubleStored

/-!
The stored-table layout reports the same two flags in nine
consecutive samples of the origin. No address, phase, edge position
or spacing test enters the detector. One warmup command allows the
first samples to be collected even for a zero at instruction zero.
-/
namespace Rule30.Double.Stored
open Mask
variable (m : Table) (s : State)

theorem sample {d : Nat} (l : d<distance m s) :
    world ((stored m).terminal m s) (-↑d) 0=Pulse.sample (span m s) (tags m s) d := by
  obtain ⟨q,h⟩ := world.strip ((stored m).terminal m s) (-↑d) 0
  exact (h 0).trans (Pulse.program_bit (Pulse.prefix m ((stored m).start m s)) _ _ l
    (world.back h))

theorem early_sample (r : Nat) :
    world ((stored m).terminal m s) (-↑((stored m).gap m s+r:Nat)) 0=
      if r<28 then
        (power (1968-r) (code m (atTime m s ((stored m).origin m s)))).testBit r
      else false := by
  obtain ⟨q,h⟩ := world.strip ((stored m).terminal m s) (-↑((stored m).gap m s+r:Nat)) 0
  have e := (stored m).early m s (world.back h)
  have u : world ((stored m).terminal m s) (-↑((stored m).gap m s+r:Nat)) 0=q.testBit 0 := h 0
  rw [u,e]
  split
  · rw [Nat.testBit_shiftRight,Nat.add_zero]
  rfl

theorem past (d : Nat) :
    Pulse.decode (fun i => world ((stored m).terminal m s) (-↑d-↑i) 0)=
      value m s (64*last m s-↑d) := by
  rw [value_back]
  by_cases a : d<distance m s
  · apply Pulse.decode_middle _ _ a
    intro i h
    rw [show -(d:Int)-↑i= -↑(d+i:Nat) by omega,sample m s h]
  have e : scheduled (span m s) (tags m s) d=0 := by
    unfold distance at a
    rw [scheduled,if_neg (by omega)]
  rw [e]
  by_cases b : d<(stored m).gap m s
  · let k := d-distance m s
    have g : (stored m).gap m s=distance m s+128 := rfl
    apply Pulse.prefix_decode m (d:=k) (by unfold k;omega)
    intro i hi
    rw [show -(d:Int)-↑i= -↑(distance m s+(k+i):Nat) by unfold k;omega,prefix_sample m s hi]
  let X := fun j : Nat => world ((stored m).terminal m s) (-↑((stored m).gap m s+j:Nat)) 0
  have h := Pulse.decode_before (represent m (atTime m s ((stored m).origin m s))) X
    (by intro j; rw [same];exact early_sample ..) (d-(stored m).gap m s)
  rw [← h]
  apply Pulse.decode_eq
  intro i _
  unfold X
  rw [show -(d:Int)-↑i= -↑((stored m).gap m s+(d-(stored m).gap m s+i):Nat) by omega]

/-- Check every tick of the signed trajectory, across both ends of
the schedule, including times before its first and after its last slot. -/
theorem temporal (z : Int) :
    Pulse.decode (fun i => world ((stored m).terminal m s) (z-64*last m s-↑i) 0)=
      value m s z := by
  by_cases h : z≤64*last m s
  · have a := past m s (64*last m s-z).toNat
    rwa [show -↑(64*last m s-z).toNat=z-64*last m s by omega,
      show 64*last m s-↑(64*last m s-z).toNat=z by omega] at a
  have v : value m s z=0 := by
    by_cases g : value m s z=0
    · exact g
    have := value_bounds g
    omega
  have a := (stored m).terminal_marked m s
  have b := (alarm_word (seed.shift ((stored m).terminal m s) 0)).mp a
  rw [Nat.shiftRight_zero] at b
  have nz : (tags m s 0).val≠0 := by
    simp only [tags,Int.natCast_zero,Int.sub_zero]
    exact last_active m s
  rw [v]
  exact Pulse.decode_after _ _ _ (fun y => world ((stored m).terminal m s) y 0) b nz
    (fun _ l => sample m s (by unfold distance;omega))
    (fun j => congrFun (world.pos _ j) 0) _ (by omega)

/-- A single extra launch. Its marker, if any, precedes the first
possible completion of a temporal word by at least eight ticks. -/
def warm := install m (prev m s)

theorem warm_at (t : Nat) :
    run (warm m s) t=world ((stored m).terminal m s) (↑t-64-64*last m s) := by
  have a : prev m s=atTime m s (-1) := by
    rw [show (-1:Int)=0-1 by rfl,atTime_pred,atTime_zero]
  rw [warm,install,a,Compiler.install_atTime,world.after]
  rw [show 64*(-1)-64*last m s+↑t=↑t-64-64*last m s by omega]

theorem startup : run (warm m s) 64=install m s := by
  rw [warm,install,Compiler.advance,step_prev]
  rfl

/-- Start checking at tick t. The newest of the nine readings is t+8. -/
def receive (x : Row) (t : Nat) := Pulse.decode (fun i => run x (t+(8-i)) 0)

theorem receive_all (t : Nat) : receive (warm m s) t=value m s (↑t-56) := by
  rw [← temporal,receive]
  apply Pulse.decode_eq
  intro i h
  rw [warm_at,show (↑(t+(8-i):Nat):Int)-64-64*last m s=
    ↑t-56-64*last m s-↑i by omega]

theorem receives (t : Nat) :
    receive (warm m s) t=3 ↔
      ∃ n : Nat, t=56+64*n ∧ done (iterateSource (Mask.step m) s n) := by
  rw [receive_all,value]
  constructor
  · intro h
    split at h
    · refine ⟨(t-56)/64,by omega,?_⟩
      rw [show ((t:Int)-56)/64=↑((t-56)/64:Nat) by omega,atTime_nat,State.tag_three] at h
      exact h
    contradiction
  rintro ⟨n,rfl,h⟩
  rw [if_pos (by omega),show ((↑(56+64*n:Nat):Int)-56)/64=↑n by omega,atTime_nat,
    State.tag_three]
  exact h

theorem temporal_halt :
    Halts (Mask.step m) done s ↔ ∃ t, receive (warm m s) t=3 := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(receives _ _ _).mpr ⟨n,rfl,h⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨n,_,g⟩ := (receives _ _ _).mp h
  exact ⟨n,g⟩

end Rule30.Double.Stored
