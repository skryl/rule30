import Rule30.WatchHeadCanalAdvance
import Rule30.WatchHeadCanalLatch

/-! Recover an intact run of stations inside a finite verified row.
This lets a wide fixed patch reduce to a small local decision. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Reach

private def slab : Nat → Nat
  | 0 => 0xf3f95bdee6
  | 1 => 0x11c0f48423a
  | 2 => 0x1a6117ce74a
  | 3 => 0xbb3b07397b
  | 4 => 0x189c989cf08
  | 5 => 0xde7ede719c
  | 6 => 0x14382439ae7
  | 7 => 0x164c7e4ea38
  | 8 => 0x13f683f2b4d
  | 9 => 0x1c12c41e974
  | 10 => 0x63e6e22f16
  | 11 => 0xb43a3761b3
  | _ => 0x1964b51329c

set_option maxHeartbeats 4000000 in
private theorem checked : ∀ t : Fin 13, slab t.val<2^41 ∧
    ∀ i : Fin 41, (slab t.val).testBit i.val=ground t.val (40-i.val) :=
  by decide +kernel

private theorem shift (b : Int) (t z : Nat) :
    lay b (t+1) (2^41*z+slab (t%13))=lay (b+41) t z := by
  funext i
  by_cases h : i≤b
  · rw [show i=b-↑(b-i).toNat by omega,lower,
      show b=b+41-41 by omega]
    simpa only [Int.add_sub_cancel] using
      ((lower (b+41) t z).west (b-i).toNat).symm
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=b+1+↑j := ⟨(i-b-1).toNat,by omega⟩
  obtain ⟨q,g⟩ := checked ⟨t%13,by omega⟩
  rw [upper,Nat.testBit_two_pow_mul_add _ q]
  split
  · rename_i l
    rw [show b+1+↑j=b+41-↑(40-j:Nat) by omega,lower]
    have v := g ⟨j,l⟩
    simpa only [ground,field,Nat.mod_mod] using v
  rw [show b+1+↑j=b+41+1+↑(j-41:Nat) by omega,upper]

def corridor : Nat → Nat → Nat → Nat
  | 0,_,z => z
  | k+1,t,z => corridor k (t+1) (2^41*z+slab (t%13))

theorem extend (b : Int) (k t z : Nat) :
    lay b (t+k) (corridor k t z)=lay (b+41*↑k) t z := by
  induction k generalizing t z with
  | zero => simp [corridor]
  | succ k ih =>
    rw [corridor,show t+(k+1)=t+1+k by omega,ih,shift]
    rw [show b+41*↑k+41=b+41*↑(k+1:Nat) by omega]

def arrives (k t z : Nat) (u y : Nat) :=
  (u%13==(t+k)%13) && (y==corridor k t z)

theorem arrived {q d k t z : Nat} (h : inspect (arrives k t z) d 0 q=true) (b : Int) :
    trace (lay b 0 q) b 0 d ∧ run (lay b 0 q) d=lay (b+41*↑k) t z := by
  obtain ⟨g,y,p,e⟩ := inspected h b
  rw [arrives,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at p
  rw [e,←extend,p.2]
  refine ⟨g,?_⟩
  funext i
  simp only [lay,ground,field,p.1]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Reach
