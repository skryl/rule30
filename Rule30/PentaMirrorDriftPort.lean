import Rule30.PentaMirrorDriftField

/-! Two neighboring candidate actuator sites. Exactly one opens per
scheduled report, independently of any earlier writes. No time input. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096

open Center.Reverse

def gate (x : Row) (i : Int) :=
  decide (i=0 ∨ i= -1) && (word x i 27 == wake)

def inject (x : Row) (b : Bool) : Row := fun i => x i || (b && gate x i)

theorem contact (f : Int → Bool) (t : Nat) (i : Int) :
    word (surface f t) i 27=wake ↔ (t+offset (rank (↑t-i)))%17=1 ∧
      ((↑t-i-head (rank (↑t-i))=0 ∧ f (rank (↑t-i))=false) ∨
       (↑t-i-head (rank (↑t-i))=26 ∧ f (rank (↑t-i))=true)) := by
  have l := (index (↑t-i)).1
  have a := live f t i
  unfold Piece.valid at a
  unfold surface
  rw [raw (live f t) (near f t),launch _ _ a]
  simp only [field,(timing _ _ _ _).1,
    specialAt _ _ _ (show 0≤(t:Int)-i-head (rank (↑t-i)) by omega)]

theorem explain (k i : Int) (t : Nat) (c : i=0 ∨ i= -1) (m : (t+offset k)%17=1)
    (p : (t:Int)-i-head k=0 ∨ (t:Int)-i-head k=26) :
    stamp k=t ∧ i= -(k%2) ∧ 0≤k := by
  have h : ((t:Int)-stamp k)%17=0 := by unfold offset at m;omega
  unfold head at p
  have a : stamp k=t := by omega
  refine ⟨a,by omega,?_⟩
  unfold stamp at a;omega

theorem available (f : Int → Bool) (t : Nat) (i : Int) :
    gate (surface f t) i=true ↔
      ∃k : Nat,t=send k ∧ i= -(↑(k%2):Int) ∧ f k=false := by
  rw [gate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,contact]
  constructor
  · rintro ⟨c,m,p⟩
    let k := rank (↑t-i)
    obtain ⟨a,b,d⟩ := explain k i t c m (p.imp And.left And.left)
    have e := (corresponding k.toNat).1
    rw [Int.toNat_of_nonneg d] at e
    refine ⟨k.toNat,by omega,by omega,?_⟩
    rw [Int.toNat_of_nonneg d]
    change (↑t-i-head k=0 ∧ f k=false) ∨ (↑t-i-head k=26 ∧ f k=true) at p
    unfold head at p
    rcases p with p|p
    · exact p.2
    omega
  rintro ⟨k,rfl,rfl,b⟩
  have h := corresponding k
  have l : 0<len k := by unfold len;omega
  have e : ↑(send k)- -(↑(k%2):Int)=head k := by unfold head;omega
  simp only [e,rankOf (head k) k (by omega) (by omega)]
  exact ⟨by omega,h.2.2,Or.inl ⟨by omega,b⟩⟩

def log (b : Bits) (t : Nat) (k : Int) :=
  if 0≤stamp k ∧ stamp k<t then b (stamp k).toNat else false

theorem fresh (b : Bits) (k : Nat) : log b (send k) k=false := by
  rw [log,(corresponding k).1,if_neg (by omega)]

theorem timed (b : Bits) (t : Nat) (i : Int) :
    gate (surface (log b t) t) i=true ↔
      ∃k : Nat,t=send k ∧ i= -(↑(k%2):Int) := by
  rw [available]
  exact ⟨fun ⟨k,u,v,_⟩ => ⟨k,u,v⟩,by rintro ⟨k,rfl,rfl⟩;exact ⟨k,rfl,rfl,fresh b k⟩⟩

end Rule30.Penta.Mirror.Drift
