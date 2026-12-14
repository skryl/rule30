import Rule30.MotorLoopBase

/-! Check each intermediate symbol together with just the following cells
needed for the second pass. A direct cone check would branch on 24 free
variables. Splitting at tick eleven reduces this to 17 and 12. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop
open Packet Plan.Packed

def cases11 : List (Nat × Nat) :=
  [(65,frame 5+2^62*3), (62,frame 53), (62,frame 93), (62,frame 101),
   (63,frame 133+2^62), (62,frame 157), (67,frame 181+2^62*6),
   (67,frame 181+2^62*28)]

set_option maxRecDepth 10000 in
private theorem first : Cone.variableTest 72 (join 1 10 681 (frame 224)) 11 67 cases11=true := by
  decide +kernel

private theorem has {w n a : Nat} (e : w%2^n=a%2^n) :
    ∃ x : Row, Above x 0 w ∧ Has x 0 n a := by
  refine ⟨fun i => w.testBit i.toNat, fun i => by simp, ?_⟩
  intro i hi
  simpa using (mod_bits e hi).symm

theorem possibilities {w n m a : Nat} {s : List (Nat × Nat)}
    (e : w%2^n=a%2^n) (ok : Cone.variableTest n a 11 m s=true) :
    ∃ p∈s, evolve w 11 % 2^(min p.1 m)=p.2 % 2^(min p.1 m) := by
  obtain ⟨x,ab,u⟩ := has e
  obtain ⟨p,hp,l⟩ := Cone.variableChoices u ok
  refine ⟨p,hp,bits_mod ?_⟩
  intro i hi
  exact ((ab.after 11) i).symm.trans (l i hi).symm

theorem joined {n w a : Nat} (e : w%2^n=a%2^n) :
    join 1 10 681 w%2^(n+10)=join 1 10 681 a%2^(n+10) := by
  apply bits_mod
  intro i hi
  have same : Plan.Packed.bit 1 (join 1 10 681 w) i 0 =
      Plan.Packed.bit 1 (join 1 10 681 a) i 0 := by
    by_cases small : i<10
    · rw [join_left (by decide) small,join_left (by decide) small]
    rw [join_right (by omega),join_right (by omega)]
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero]
    exact mod_bits e (by omega)
  simpa [Plan.Packed.bit] using same

set_option maxHeartbeats 2000000 in
theorem intermediate (x : Nat) :
    ∃ p∈cases11, middle x%2^(min p.1 67)=p.2%2^(min p.1 67) := by
  have e : load x%2^62=frame 224%2^62 := by unfold load;omega
  unfold middle advance
  exact @possibilities (join 1 10 681 (load x)) 72 67 (join 1 10 681 (frame 224)) cases11 (joined e) first

theorem starts (x : Nat) : trigger (load x)=false := by
  unfold trigger load frame fixed
  exact decide_eq_false (by omega)

theorem preserved (x : Nat) : middle x%2^54=fixed := by
  obtain ⟨p,hp,e⟩ := intermediate x
  simp only [cases11,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [frame,fixed,Nat.min_def] at e ⊢ <;> omega

theorem continues (x : Nat) : trigger (middle x)=false := by
  have h := preserved x
  unfold trigger
  unfold fixed at h
  exact decide_eq_false (by omega)

end Rule30.Quick.Seven.Library.Steer.Motor.Loop
