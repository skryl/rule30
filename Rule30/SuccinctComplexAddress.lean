import Rule30.SuccinctComplexNor

/-!
A single tree encodes a circuit's whole truth table on an arithmetic
progression. The low part of every queried index is the same. A spare
base-four digit per input keeps successive moduli far enough apart
to fit each two-copy block inside its parent.
-/
namespace Rule30.Succinct.Complex.Nor
set_option maxHeartbeats 2500000
set_option Elab.async false

def value : List Bool → Nat
  | [] => 0
  | b::v => b.toNat * 2^v.length + value v

theorem short (v : List Bool) : value v<2^v.length := by
  induction v with
  | nil => decide
  | cons b v ih =>
    have h := Nat.mul_le_mul_right (2^v.length) (Bool.toNat_le b)
    rw [value,List.length_cons,Nat.pow_succ']
    omega

def bias : Nat → Nat
  | 0 => 0
  | r+1 => 4^r + bias r

theorem lower (r : Nat) : bias r<4^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [bias,Nat.pow_succ'];omega

def stride (m : Nat) (p : Program) := 4^m*cap p

def span (m : Nat) (p : Program) (r : Nat) := 2^r * stride m p + 4^r * cap p

def pivot (m : Nat) (p : Program) (o r i : Nat) := span m p r + weight p o i

theorem enough (p : Program) (m o r i : Nat) :
    2*pivot m p o r i≤span m p (r+1) := by
  have a := light p o i
  have b := Nat.mul_le_mul_right (cap p) (show 1≤4^r from Nat.pow_pos (by decide))
  unfold pivot span
  rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 4]
  omega

/-- The two copies under a gate correspond to leading address digits
zero and one. The child has the same syntax in both cases. -/
def feed (m : Nat) (p : Program) (o : Nat) : Nat → Nat → Word
  | 0, i => fill (span m p 0) (.copies (4^m) (logic o p i))
  | r+1, i =>
    fill (span m p (r+1)) (.copies 2 (fill (pivot m p o r i) (feed m p o r (i+1))))

theorem size (m : Nat) (p : Program) (o r i : Nat) :
    (feed m p o r i).width=span m p r := by
  induction r generalizing i with
  | zero =>
    rw [feed]
    apply fill_width
    rw [Word.width,width,span,Nat.pow_zero,Nat.one_mul,stride]
    omega
  | succ r ih =>
    rw [feed]
    apply fill_width
    rw [Word.width,fill_width (by rw [ih,pivot];omega)]
    exact enough _ _ _ _ _

theorem side (u : Word) (b : Bool) {x k n : Nat} (e : x<u.width) (l : u.width≤k) :
    (fill n (.copies 2 (fill k u))).bit ((if b then k else 0)+x)=u.bit x := by
  have a : (if b then k else 0)+x<2*(fill k u).width := by
    rw [fill_width l]
    split <;> omega
  rw [fill_bit (show _<(Word.copies 2 (fill k u)).width from a),
    Word.copies_bit _ _ _ a,fill_width l]
  cases b
  · rw [if_neg (by decide),Nat.zero_add,Nat.mod_eq_of_lt (by omega),fill_bit e]
  rw [if_pos rfl,Nat.mod_eq_sub_mod (by omega),Nat.add_sub_cancel_left,
    Nat.mod_eq_of_lt (by omega),fill_bit e]

def loc (p : Program) (o : Nat) (h : List Bool) (d r : Nat) :=
  (d+bias r)*cap p + index p o h

def carry (d r : Nat) (b : Bool) := if b then d else d+4^r

theorem step (p : Program) (o : Nat) (h : List Bool) (d r : Nat) (b : Bool) :
    loc p o h d (r+1)=(if b then 4^r*cap p+weight p o h.length else 0)+
      loc p o (h++[b]) (carry d r b) r := by
  unfold loc carry
  rw [bias,subtract p o h b]
  cases b <;> simp only [if_true,Bool.false_eq_true,if_false,Nat.add_mul] <;> omega

theorem advance (m : Nat) (p : Program) (o : Nat) (h : List Bool) (d : Nat)
    (b : Bool) (v : List Bool) :
    value (b::v)*stride m p + loc p o h d (b::v).length=
      (if b then pivot m p o v.length h.length else 0)+
        (value v*stride m p + loc p o (h++[b]) (carry d v.length b) v.length) := by
  rw [value,List.length_cons,step _ _ _ _ _ b,Nat.add_mul,Nat.mul_assoc]
  cases b <;> simp only [pivot,span,Bool.toNat_true,Bool.toNat_false,Nat.zero_mul,
    Nat.one_mul,if_true,Bool.false_eq_true,if_false] <;> omega

theorem close (m : Nat) (p : Program) (o : Nat) (h : List Bool) (d : Nat) (v : List Bool)
    (l : loc p o h d v.length<stride m p) :
    (feed m p o v.length h.length).bit (value v * stride m p + loc p o h d v.length)=
      eval p o (h++v) := by
  induction v generalizing h d with
  | nil =>
    rw [List.length_nil,feed,value,Nat.zero_mul,Nat.zero_add,List.append_nil]
    have e : loc p o h d 0<(Word.copies (4^m) (logic o p h.length)).width := by
      rw [Word.width,width];exact l
    rw [fill_bit e,Word.copies_bit _ _ _ e,width,loc,Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (bound p o h),accessible]
  | cons b v ih =>
    let h' := h++[b]
    let d' := carry d v.length b
    have e : loc p o h' d' v.length<stride m p := by
      rw [List.length_cons,step _ _ _ _ _ b] at l
      unfold h' d'
      omega
    have a := Nat.mul_le_mul_right (stride m p) (Nat.succ_le_of_lt (short v))
    rw [Nat.succ_mul] at a
    have k : value v*stride m p+loc p o h' d' v.length<
        (feed m p o v.length (h.length+1)).width := by
      rw [size,span];omega
    have t := ih h' d' e
    have u : h'.length=h.length+1 := by simp [h']
    have z : h'++v=h++b::v := by simp [h']
    rw [u,z] at t
    rw [advance,List.length_cons,feed,side _ b k (by rw [size,pivot];omega)]
    exact t

def start (m : Nat) (p : Program) (o : Nat) := loc p o [] 0 m

theorem fits (m : Nat) (p : Program) (o : Nat) : start m p o<stride m p := by
  have a := Nat.mul_le_mul_right (cap p) (Nat.succ_le_of_lt (lower m))
  rw [Nat.succ_mul] at a
  have b := bound p o []
  unfold start loc stride
  rw [Nat.zero_add]
  omega

def table (m : Nat) (p : Program) (o : Nat) := feed m p o m 0

theorem tableSize (m : Nat) (p : Program) (o : Nat) :
    (table m p o).width=(2^m+1)*stride m p := by
  rw [table,size,span,Nat.add_mul,Nat.one_mul]
  rfl

theorem access (v : List Bool) (p : Program) (o : Nat) :
    (table v.length p o).bit (value v*stride v.length p + start v.length p o)=eval p o v :=
  close _ _ _ [] 0 v (fits _ _ _)

end Rule30.Succinct.Complex.Nor
