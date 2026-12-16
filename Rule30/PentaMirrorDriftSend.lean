import Rule30.PentaMirrorDriftPort

/-! At this launch phase the two 26-cell tiles differ in exactly
their rightmost cell. A single raw OR realizes the record change. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096

theorem single (k : Int) (b : Bool) {t : Nat} (e : t%17=1) {j : Int} (l : 0≤j) :
    (segment k b t j).bit =
      ((segment k false t j).bit || (b && decide (j=0))) := by
  have a : ∀ y : Bool, ∀ r : Fin 26,
      (HiddenTile.clock y 1).testBit r.val =
       ((HiddenTile.clock false 1).testBit r.val || (y && decide (r.val=25))) := by
    decide +kernel
  by_cases h : j<26
  · have z := a b ⟨(25-j).toNat,by omega⟩
    rw [segment,segment,if_pos h,if_pos h]
    simp only [Piece.bit,chunk]
    rw [←HiddenTile.clock_mod b t,←HiddenTile.clock_mod false t,e]
    simpa only [show (25-j).toNat=25 ↔ j=0 by omega] using z
  have f : j≠0 := by omega
  simp only [segment,if_neg h,decide_eq_false f,Bool.and_false,Bool.or_false]
  (repeat' split) <;> rfl

theorem phase (k : Int) (t : Nat) (e : stamp k=t) : (t+offset k)%17=1 := by
  unfold offset
  rw [e]
  omega

theorem detected (b : Bits) (t : Nat) (i : Int) :
    gate (surface (log b t) t) i =
    decide (stamp (rank (↑t-i))=t ∧ ↑t-i-head (rank (↑t-i))=0) := by
  apply Bool.eq_iff_iff.mpr
  rw [gate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,contact,decide_eq_true_eq]
  let k := rank ((t:Int)-i)
  constructor
  · rintro ⟨c,m,p⟩
    obtain ⟨a,d,_⟩ := explain k i t c m (p.imp And.left And.left)
    exact ⟨a,by change (t:Int)-i-head k=0;unfold head;omega⟩
  rintro ⟨a,d⟩
  refine ⟨?_,phase k t a,Or.inl ⟨d,?_⟩⟩
  · unfold head at d;omega
  rw [log,a,if_neg (by omega)]

theorem stored (b : Bits) (t : Nat) :
    inject (surface (log b t) t) (b t)=surface (log b (t+1)) t := by
  funext i
  rw [inject,detected]
  let u := (t:Int)-i
  let k := rank u
  change ((segment k (log b t k) (t+offset k) (u-head k)).bit ||
    (b t && decide (stamp k=t ∧ u-head k=0)))=
    (segment k (log b (t+1) k) (t+offset k) (u-head k)).bit
  by_cases e : stamp k=t
  · have m : 0≤u-head k := by have := (index u).1;unfold k;omega
    have x : log b t k=false := by rw [log,e,if_neg (by omega)]
    have y : log b (t+1) k=b t := by rw [log,e,if_pos (by omega),Int.toNat_ofNat]
    rw [x,y,single k (b t) (phase k t e) m]
    simp [e]
  have a : log b (t+1) k=log b t k := by
    rw [log,log];split <;> split <;> first | rfl | omega
  simp [a,e]

def stock := surface (fun _ => false) 0

def travel (b : Bits) : Nat → Row
  | 0 => stock
  | t+1 => step (inject (travel b t) (b t))

theorem current (b : Bits) (t : Nat) : travel b t=surface (log b t) t := by
  induction t with
  | zero =>
    have h : log b 0=(fun _ => false) := by funext i;rw [log,if_neg (by omega)]
    rw [h];rfl
  | succ t ih => rw [travel,ih,stored,full]

theorem punctual (b : Bits) (t : Nat) (i : Int) :
    gate (travel b t) i=true ↔ ∃ k : Nat,t=send k ∧ i= -(↑(k%2):Int) := by
  rw [current,timed]

end Rule30.Penta.Mirror.Drift
