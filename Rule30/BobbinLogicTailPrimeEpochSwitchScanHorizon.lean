import Rule30.BobbinLogicTailPrimeEpochSwitchScanSharp

/-! Explicit detector horizons for a head traveling west at one
site per tick. This argument does not apply to a slower head that
can get arbitrarily far behind the advancing edge. -/

namespace Rule30.WriteChain.Scan.West

open Carrier (ray advance)
open Clock (Returns)
open Plan.Packed (pack pack_lt pack_bit)

set_option maxHeartbeats 5000000

variable {x : Row} {i : Int} {q s p : Nat}

def Exterior (x : Row) (i : Int) (q : Nat) := ∀j, j≤i → x (j-↑q)=x j

theorem Exterior.after (h : Exterior x i q) (t : Nat) : Exterior (ray x t) i q := by
  induction t with
  | zero => simpa [Exterior,ray,run] using h
  | succ t ih =>
    intro j hj
    rw [advance,advance,show j-↑q-2=j-2-↑q by omega,show j-↑q-1=j-1-↑q by omega,
      ih _ (by omega),ih _ (by omega),ih _ hj]

/-- All bits in the moving western half-line, starting at site i-t. -/
def view (x : Row) (i : Int) (t : Nat) : Nat → Bool := fun k => ray x t (i-↑k)

theorem Exterior.start (h : Exterior x i q) (hq : 0<q) :
    ∃s p, 0<p ∧ s+p≤2^q ∧ Returns x i s p := by
  obtain ⟨s,u,e,b,m⟩ := Cascade.duplicate (2^q) (fun t => pack (view x i t) q)
    (fun _ => pack_lt _ _)
  refine ⟨s,u-s,by omega,by omega,?_⟩
  have same (k : Nat) : view x i u k=view x i s k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases l : k<q
      · have a := congrArg (fun n => n.testBit k) m.symm
        simpa [pack_bit,l] using a
      have a := ih (k-q) (by omega)
      unfold view at *
      rw [show i-↑k=i-↑(k-q:Nat)-↑q by omega,
        h.after u _ (by omega),h.after s _ (by omega),a]
  intro j hj
  rw [Nat.add_sub_of_le (by omega : s≤u)]
  have v := same (i-j).toNat
  unfold view at v
  rwa [show i-↑(i-j).toNat=j by omega] at v

def horizon (q k : Nat) := 6*2^(q+k)+2*k

theorem Exterior.repeat (h : Exterior x i q) (hq : 0<q) (k : Nat) :
    ∃s p, 0<p ∧ s+p≤horizon q k ∧ Returns x (i+↑(5*k:Nat)) s p := by
  obtain ⟨s,p,a,b,e⟩ := h.start hq
  refine ⟨_,_,Nat.mul_pos a (Nat.two_pow_pos k),?_,blocks e a k⟩
  have l := Nat.mul_le_mul_right (2^k) b
  rw [Nat.add_mul] at l
  have u := Nat.le_mul_of_pos_right s (Nat.two_pow_pos k)
  have v := Nat.le_mul_of_pos_right p (Nat.two_pow_pos k)
  rw [horizon,Nat.pow_add]
  omega

theorem limited (h : Returns x i s p) (hp : 0<p) (test : (Nat → Bool) → Prop) :
    (∃t, test (view x i t)) ↔ ∃t, t<s+p ∧ test (view x i t) := by
  constructor
  · rintro ⟨t,e⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases l : t<s+p
      · exact ⟨t,l,e⟩
      have f : view x i t=view x i (t-p) := by
        funext j
        have a := h.later (show s≤t-p by omega) (i-↑j) (by omega)
        rwa [Nat.sub_add_cancel (by omega : p≤t)] at a
      exact ih (t-p) (by omega) (f ▸ e)
  rintro ⟨t,_,e⟩
  exact ⟨t,e⟩

/-- A fixed predicate on any part of a moving half-line needs to
be checked only before this computable time bound. -/
theorem Exterior.detect (h : Exterior x i q) (hq : 0<q) (k : Nat)
    (test : (Nat → Bool) → Prop) :
    (∃t, test (view x (i+↑(5*k:Nat)) t)) ↔
      ∃t, t<horizon q k ∧ test (view x (i+↑(5*k:Nat)) t) := by
  obtain ⟨s,p,a,b,e⟩ := h.repeat hq k
  constructor
  · intro z
    obtain ⟨t,l,u⟩ := (limited e a test).mp z
    exact ⟨t,by omega,u⟩
  rintro ⟨t,_,z⟩
  exact ⟨t,z⟩

end Rule30.WriteChain.Scan.West
