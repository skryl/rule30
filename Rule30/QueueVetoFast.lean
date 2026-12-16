import Rule30.QueueVetoSpeed

/-! Every permitted first-transfer lag is attained by one finite
initial word that also reaches every further station at full speed. -/
namespace Rule30.QueueVeto.Speed
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Contact
variable {x : Row} {b : Int} {a t u : Nat}
open Plan.Packed

def Fast (b : Int) (p z d : Nat) :=
  First (lay b p z) b 0 ∧ lagAt (lay b p z) b p 0+115=d ∧
  ∀ n : Nat, First (lay b p z) (b-41*↑(n+1:Nat)) (d+129*n)

private theorem relocate {p z w : Nat} (b : Int)
    (q : ∀ i : Fin 41, w.testBit (40-i.val)=ground p i.val)
    (e : w>>>41=z) : lay b p z=lay (b-41) (p+1) w := by
  funext j
  by_cases l : j≤b
  · obtain ⟨i,rfl⟩ : ∃ i : Nat, j=b-↑i := ⟨(b-j).toNat,by omega⟩
    rw [lower]
    by_cases k : i<41
    · rw [show b-↑i=b-41+1+↑(40-i:Nat) by omega,upper]
      exact (q ⟨i,k⟩).symm
    obtain ⟨m,rfl⟩ : ∃ m : Nat, i=m+41 := ⟨i-41,by omega⟩
    rw [show b-↑(m+41:Nat)=b-41-↑m by omega,lower,ground,skew]
    rfl
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=b+1+↑i := ⟨(j-b-1).toNat,by omega⟩
  rw [upper,show b+1+↑i=b-41+1+↑(41+i:Nat) by omega,upper,←e,Nat.testBit_shiftRight]

private theorem speed {p z d : Nat} (b : Int) (w : Nat)
    (q : ∀ i : Fin 41, w.testBit (40-i.val)=ground p i.val) (e : w>>>41=z)
    (start : clock p=false ∧ z.testBit 0=true)
    (pace : delay (p%13) (pack (fun i => z.testBit (i+1)) 3)+115=d)
    (send : inspect sends d (p+1) w=true) : Fast b p z d := by
  refine ⟨⟨⟨(lower b p z).current.trans start.1,(top ..).trans start.2⟩,fun j l => by omega⟩,?_,?_⟩
  · have r : east (lay b p z) b=pack (fun i => z.testBit (i+1)) 3 := by
      unfold east
      congr 1
      funext i
      rw [show b+2+↑i=b+1+↑(i+1:Nat) by omega,upper]
    rw [lagAt,run,r]
    exact pace
  intro n
  rw [relocate b q e,show b-41*↑(n+1:Nat)=b-41-41*↑n by omega]
  obtain ⟨h,k⟩ := signal send (b-41)
  exact (deliver h k n).1

theorem fastest (b : Int) : Fast b 0 0x1d 127 :=
  speed b 0x3af3f95bdee6 (by decide +kernel) rfl (by decide) rfl (by decide +kernel)

theorem third (b : Int) : Fast b 3 0x43 137 :=
  speed b 0x86bb3b07397b (by decide +kernel) rfl (by decide) rfl (by decide +kernel)

theorem fifth (b : Int) : Fast b 5 0x7 135 :=
  speed b 0xede7ede719c (by decide +kernel) rfl (by decide) rfl (by decide +kernel)

theorem short (b : Int) : Fast b 10 0x1 130 :=
  speed b 0x263e6e22f16 (by decide +kernel) rfl (by decide) rfl (by decide +kernel)

theorem long (b : Int) : Fast b 10 0x3f 143 :=
  speed b 0x7e63e6e22f16 (by decide +kernel) rfl (by decide) rfl (by decide +kernel)

theorem eleventh (b : Int) : Fast b 11 0x1d 129 :=
  speed b 0x3ab43a3761b3 (by decide +kernel) rfl (by decide) rfl (by decide +kernel)

end Rule30.QueueVeto.Speed
