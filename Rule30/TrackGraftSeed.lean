import Rule30.TrackBrakeCarrier

/-! A single high generates a second X contact. Its Y continuation
starts one epoch later, so both positions are available for an
unrelated initial letter in the first round. -/
namespace Rule30.TrackGraft
open TrackBrake
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def pattern (b : Bool) (k : Nat) : Nat :=
  if !b then 0
  else if k=0 then 0x7bab244d6055bdb966ef4b967b
  else if k=1 then 0x8ad3982de77ae0cf52be0ce4fa4f4b967b
  else if phase k then 0x48d549866c77ae0cf52be0ce4fa4f4b967b
  else 0x554c8d4db12f7eaf3ba7ebb6266ef4b967b

def erase (u j : Nat) := TrackBrake.iterate (u ^^^ (1 <<< j)) 84 % 2^139

private theorem periodic (b : Bool) (k : Nat) (g : 2≤k) :
    pattern b (k+2)=pattern b k := by
  have e : phase (k+2)=phase k := by rw [phase,phase,show (k+2)%2=k%2 by omega]
  simp [pattern,e,show k≠0 by omega,show k≠1 by omega]

theorem representative (k : Nat) :
    ∃j : Fin 4, (j.val=0 ↔ k=0) ∧ (j.val=1 ↔ k=1) ∧ j.val%2=k%2 ∧
    ∀b : Bool,pattern b k=pattern b j.val ∧ pattern b (k+1)=pattern b (j.val+1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k<4
    · exact ⟨⟨k,h⟩,Iff.rfl,Iff.rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨j,a,b,c,d⟩ := ih (k-2) (by omega)
    refine ⟨j,by omega,by omega,by omega,fun x => ?_⟩
    rw [←(d x).1,←(d x).2,←periodic x (k-2) (by omega),←periodic x (k-2+1) (by omega),
      Nat.sub_add_cancel (by omega),show k-2+1+2=k+1 by omega]
    exact ⟨rfl,rfl⟩

theorem advance (b : Bool) (k : Nat) :
    TrackBrake.iterate (pattern b k) 84 % 2^139=pattern b (k+1) := by
  obtain ⟨j,_,_,_,e⟩ := representative k
  rw [(e b).1,(e b).2]
  exact (show ∀c : Bool,∀i : Fin 4,TrackBrake.iterate (pattern c i.val) 84 % 2^139=
    pattern c (i.val+1) by decide +kernel) b j

theorem runs (b : Bool) (k : Nat) :
    Holds (view (digit b.toNat) (clock k)) 139 (pattern b k) := by
  induction k with
  | zero =>
    have h : Holds (digit b.toNat) 139 b.toNat := fun _ _ => rfl
    have r : TrackBrake.iterate b.toNat 51 % 2^139=pattern b 0 := by cases b <;> decide +kernel
    rw [←r]
    exact h.after 51
  | succ k ih =>
    rw [show clock (k+1)=clock k+84 by unfold clock;omega,again,←advance]
    exact ih.after 84

theorem panels (b : Bool) (k : Nat) :
    let x := pattern b (2*k)
    let y := pattern b (2*k+1)
    x.testBit 0=b ∧ x.testBit 46=(b && decide (0<k)) ∧
    y.testBit 0=b ∧ y.testBit 3=b ∧ y.testBit 138=(b && decide (0<k)) := by
  obtain ⟨j,l,h,p,e⟩ := representative (2*k)
  dsimp only
  rw [(e b).1,(e b).2]
  have t : j.val=0 ∨ j.val=2 := by omega
  simp only [show 0<k ↔ j.val=2 by omega]
  rcases t with t|t <;> rw [t] <;> cases b <;> decide +kernel

theorem responses (k : Nat) :
    let x := pattern true (2*k)
    let y := pattern true (2*k+1)
    (erase x 0).testBit 0=false ∧ (erase x 0).testBit 3=false ∧
    (erase y 0).testBit 0=false ∧ (erase y 3).testBit 46=false ∧
    (0<k → (erase x 46).testBit 138=false) := by
  obtain ⟨j,l,h,p,e⟩ := representative (2*k)
  dsimp only
  rw [(e true).1,(e true).2]
  have t : j.val=0 ∨ j.val=2 := by omega
  simp only [show 0<k ↔ j.val=2 by omega]
  rcases t with t|t <;> rw [t] <;> decide +kernel

end Rule30.TrackGraft
