import Rule30.PentaTollSwiftWakeFullControl

/-!
Different numerical answers are visible in the sequence of fresh
writes on every higher digit. A write is compared at each orbit's
own actual digit, with identical old targets and distinct controls.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
open Clock Carrier CounterSpread
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {a b c d e f : Bool} {j k n : Nat}

theorem different (g : a.toNat+b.toNat+c.toNat≠d.toNat+e.toNat+f.toNat)
    (t : Nat) : ¬Agree 29 (ray (seed a b c) t) (ray (seed d e f) t) := by
  intro h
  have u := h.after (time t-t)
  rw [←Carrier.add,←Carrier.add,Nat.add_sub_of_le (by unfold time;omega : t≤time t)] at u
  have v := arithmetic a b c t
  dsimp only at v
  rw [u 27 (by decide),u 29 (by decide)] at v
  exact g (v.symm.trans (arithmetic d e f t))

theorem beyond (h : Tap (seed a b c) (2^(n+3)) j) : 29<j := by
  have q := (period a b c).times (2^n)
  rw [show 8*2^n=2^(n+3) by rw [Nat.pow_add,Nat.mul_comm]] at q
  have e := h.outside q
  omega

theorem recurring (g : a.toNat+b.toNat+c.toNat≠d.toNat+e.toNat+f.toNat)
    (h : Tap (seed a b c) (2^(n+3)) j) (u : Tap (seed d e f) (2^(n+3)) k) :
    let p := 2^(n+3)
    Recurs (seed a b c) (seed d e f) p j k (max ((j-1)*p) ((k-1)*p)) := by
  intro p t v
  have l := beyond h
  have r : (j-1)*p≤t := by omega
  have s : (k-1)*p≤t := by omega
  obtain ⟨w,m,q,z⟩ := (change_iff (root a b c) (root d e f) h u
    (Nat.two_pow_pos _) r s).mpr (fun e => different g t (fun i b => e.2 i (by omega)))
  have y := z.gate h u (Nat.le_trans r m) (Nat.le_trans s m)
  exact ⟨w,m,q,y,y.switch h u (Nat.le_trans r m) (Nat.le_trans s m)⟩

theorem higher (g : a.toNat+b.toNat+c.toNat≠d.toNat+e.toNat+f.toNat) (n : Nat) :
    let x := seed a b c
    let y := seed d e f
    let p := 2^(n+3)
    ∃ j k,n<j ∧ n<k ∧ 29<j ∧ 29<k ∧ Tap x p j ∧ Tap y p k ∧
      Recurs x y p j k (max ((j-1)*p) ((k-1)*p)) := by
  have u := root a b c
  have v := root d e f
  obtain ⟨j,h⟩ := u.clocks (Nat.two_pow_pos (n+3))
  obtain ⟨k,z⟩ := v.clocks (Nat.two_pow_pos (n+3))
  have r := farther u h
  have s := farther v z
  exact ⟨j,k,by omega,by omega,beyond h,beyond z,h,z,recurring g h z⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
