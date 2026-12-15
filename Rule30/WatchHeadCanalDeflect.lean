import Rule30.WatchHeadCanalGate

/-! Independently lower the same pin after suppressing the generated
write. A local 01 reappears at the correct tick but fails to cross
the very first 41-site interval. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

def extend (z : Nat) := 0xb43a3761b3+2^41*z

private theorem west (b : Int) (t z : Nat) (p : t%13=11) :
    lay b t z=lay (b-41) 12 (extend z) := by
  have l := (lower b t z).phase (u:=11) p
  funext j
  by_cases h : j≤b-41
  · obtain ⟨i,rfl⟩ : ∃ i : Nat,j=b-41-↑i := ⟨(b-41-j).toNat,by omega⟩
    rw [l.west,lower]
  obtain ⟨i,rfl⟩ : ∃ i : Nat,j=b-41+1+↑i := ⟨(j-(b-41+1)).toNat,by omega⟩
  rw [upper (b-41),extend,Nat.add_comm,Nat.testBit_two_pow_mul_add _
    (by decide : 0xb43a3761b3<2^41)]
  split
  · rename_i hi
    have a : ∀ i : Fin 41, (0xb43a3761b3:Nat).testBit i.val=ground 11 (40-i.val) :=
      by decide +kernel
    rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,l]
    exact (a ⟨i,hi⟩).symm
  rw [show b-41+1+↑i=b+1+↑(i-41:Nat) by omega,upper]

private def blocked (t z : Nat) :=
  ((t%13==11) && (z%65536==0x6fb)) && inspect sleeps 183 12 (extend z)

private def switched (t z : Nat) :=
  z.testBit 3 && inspect blocked 11 t (z ^^^ 2^3)

private def replay (t z : Nat) := inspect switched 935 t (z ^^^ 2^247)

set_option Elab.async false
set_option maxRecDepth 30000 in
set_option maxHeartbeats 32000000 in
private theorem found : inspect replay 196 0 (fuel [true])=true := by decide +kernel

def changedPort (n : Nat) := run (edited n) 935
def deflected (n : Nat) := flip (changedPort n) (site n+4)

theorem contrast (n : Nat) :
    changedPort n (site n+4)=true ∧
    First (deflected n) (site n) 11 ∧
    Has (run (deflected n) 11) (site n+1) 16 0x6fb ∧
    Off (deflected n) (site n-41) := by
  obtain ⟨_,x,h,e⟩ := inspected found (site n)
  obtain ⟨_,y,g,f⟩ := inspected (ok:=switched) (k:=935) (t:=0+196)
    (z:=x ^^^ 2^247) h (site n)
  rw [switched,Bool.and_eq_true] at g
  obtain ⟨tr,z,v,w⟩ := inspected g.2 (site n)
  have d : changedPort n=lay (site n) (0+196+935) y := by
    rw [changedPort,edited,board,e,show site n+248=site n+1+↑(247:Nat) by omega,
      complement,f]
  rw [d,deflected,d,show site n+4=site n+1+↑(3:Nat) by omega,upper,g.1,complement]
  rw [blocked,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at v
  refine ⟨rfl,⟨?_,fun i l => (tr.1 i l).2⟩,?_,?_⟩
  · rw [w,hit,(lower _ _ _).current,top]
    have a : z%2^16=0x6fb := v.1.2
    rw [←show (z%2^16).testBit 0=z.testBit 0 by simp [Nat.testBit_mod_two_pow],a]
    decide
  · intro i hi
    have a : z%2^16=0x6fb := v.1.2
    rw [w,upper,←a,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  intro i t
  by_cases l : t<11
  · rw [show site n-41-41*↑i=site n-41*↑(i+1:Nat) by omega]
    exact tr.dark (i+1) t l
  rw [show t=11+(t-11) by omega,run_add,w,west _ _ _ v.1.1]
  exact silent v.2 _ i _

theorem rejected (n : Nat) : ¬Watched.alarm.eventually (deflected (n+1)) := by
  have h := (contrast (n+1)).2.2.2
  rw [show site (n+1)-41=site n by unfold site;omega] at h
  exact absent h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
