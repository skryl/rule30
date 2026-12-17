import Rule30.TrackLyricWestProbeTapsInvert

/-! A bounded pointer marks candidate octal positions after the
fixed period prefix. Skipping the zeroth group avoids the unit
offset in the observed rank. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Stretch (exponent)
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

structure Pointer (p : CTS.Program) where
  skip : Fin (exponent p+4)
  slot : Fin (3*p.size)

def indexAt (p : CTS.Program) (j : Nat) : Pointer p :=
  ⟨⟨min j (exponent p+3),by omega⟩,
    ⟨(j-exponent p)%(3*p.size),Nat.mod_lt _ (Nat.mul_pos (by decide) p.positive)⟩⟩
def inc {p : CTS.Program} (d : Pointer p) : Pointer p :=
  let add := decide (exponent p≤d.skip.val)
  ⟨⟨min (d.skip.val+1) (exponent p+3),by omega⟩,
    ⟨(d.slot.val+add.toNat)%(3*p.size),Nat.mod_lt _ (Nat.mul_pos (by decide) p.positive)⟩⟩
def candidate {p : CTS.Program} (d : Pointer p) :=
  decide (d.skip.val=exponent p+3 ∧ d.slot.val%3=0)
def phaseAt {p : CTS.Program} (d : Pointer p) : Fin p.size :=
  ⟨d.slot.val/3%p.size,Nat.mod_lt _ p.positive⟩

variable {p : CTS.Program} {h k j i : Nat} {w v : Word}

theorem pointer (p : CTS.Program) (j : Nat) : inc (indexAt p j)=indexAt p (j+1) := by
  unfold inc indexAt
  dsimp only
  congr 1
  · apply Fin.ext;dsimp;omega
  apply Fin.ext
  dsimp only
  rw [Nat.mod_add_mod]
  congr 1
  by_cases a : exponent p≤j
  · rw [decide_eq_true (by omega),Bool.toNat_true];omega
  rw [decide_eq_false (by omega),Bool.toNat_false];omega

theorem marks (p : CTS.Program) (j : Nat) :
    candidate (indexAt p j)=true ↔ ∃k,0<k ∧ j=exponent p+3*k := by
  rw [candidate,decide_eq_true_eq,indexAt]
  dsimp only
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 p.size)]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨(j-exponent p)/3,by omega,by omega⟩
  rintro ⟨k,a,b⟩
  omega

theorem instruction (p : CTS.Program) (k : Nat) :
    phaseAt (indexAt p (exponent p+3*k))=Queue.phase p (3*k) := by
  apply Fin.ext
  dsimp only [phaseAt,indexAt,Queue.phase]
  rw [Nat.add_sub_cancel_left,Nat.mod_mul_right_div_self,Nat.mod_mod]

theorem shift (e : h=Queue.body w+scale k v) (l : j≤k) :
    h/8^j=Queue.body (w.drop j)+scale (k-j) v := by
  induction j generalizing h k w with
  | zero => simp [e]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Digits.tailDrop,Nat.pow_succ',←Nat.div_div_eq_div_mul,
        show k+1-(j+1)=k-j by omega]
      exact ih (Probe.strip _ _ _ _ e).2 (by omega)

theorem oddBit (e : h=Queue.body w+1+scale k v) (l : j≤k) (a : 0<j) :
    h.testBit (3*j)=true ↔ j=k := by
  have q := Queue.twice w
  have d : h-1=Queue.body w+scale k v := by omega
  have m : h%2=1 := by
    cases k with
    | zero => omega
    | succ k =>
      have := (Probe.strip _ _ _ _ d).1
      omega
  have y : ¬8^j ∣ h := by
    intro b
    have r : 2 ∣ 8^j := by
      cases j with
      | zero => omega
      | succ j => rw [Nat.pow_succ'];exact ⟨4*8^j,by omega⟩
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans r b)
    omega
  have z : h/8^j=(h-1)/8^j := by
    have b : h-1+1=h := by omega
    have g := Nat.succ_div_of_not_dvd (by rw [b];exact y : ¬8^j ∣ h-1+1)
    rwa [b] at g
  rw [Nat.testBit_to_div_mod,decide_eq_true_eq,Nat.pow_mul,
    show 2^3=(8:Nat) by rfl,z,shift d l]
  have r := Queue.twice (w.drop j)
  have u := Queue.twice v
  cases b : k-j with
  | zero => rw [scale,Nat.pow_zero,Nat.one_mul];omega
  | succ x => rw [scale,Nat.pow_succ',Nat.mul_assoc];omega

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
