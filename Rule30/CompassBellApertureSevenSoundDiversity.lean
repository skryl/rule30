import Rule30.CompassBellApertureSevenSoundDials

/-! One choice of the reference phase works for at least
two to the m distinct neutral prefixes, at one fixed length. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
open SparseTag

def overhead (n : Nat) := 1+(Ratio.address n-84*(n+1)-3)
def width (n m : Nat) := overhead n+m
def bits (p i : Nat) : Bits := List.ofFn fun j : Fin p => i.testBit j.val

theorem bitLength (p i : Nat) : (bits p i).length=p := List.length_ofFn

theorem bitUnique (p i j : Nat) (a : i<2^p) (b : j<2^p)
    (e : bits p i=bits p j) : i=j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases z : k<p
  · have g := congrArg (fun w : Bits => w[k]?) e
    simpa [bits,z] using g
  have t := Nat.pow_le_pow_right (by decide : 0<2) (show p≤k by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a t),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b t)]

private theorem split (f : Nat → Nat) (l : List Nat) (r : Nat) :
    (l.filter (fun i => decide (f i<r+1))).length=
      (l.filter (fun i => decide (f i<r))).length+
      (l.filter (fun i => f i==r)).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    rcases Nat.lt_trichotomy (f i) r with a|a|a
    · rw [if_pos (decide_eq_true (by omega)),if_pos (decide_eq_true a),
        if_neg (by simp;omega),List.length_cons,List.length_cons,ih];omega
    · rw [if_pos (decide_eq_true (by omega)),if_neg (by simp;omega),
        if_pos (by simp [a]),List.length_cons,List.length_cons,ih];omega
    rw [if_neg (by simp;omega),if_neg (by simp;omega),if_neg (by simp;omega)]
    exact ih

variable (n m : Nat)

def pick (i : Nat) := dial (bits (width n m) i) n
def packet (r : Nat) := (List.range (2^width n m)).filter (fun i => pick n m i==r)

theorem population : 2^width n m=slots n*2^m := by
  rw [width,overhead,slots,Tide.stride,Nat.pow_add,Nat.pow_add,Nat.pow_one]

theorem many : ∃r,r<slots n ∧ 2^m≤(packet n m r).length := by
  apply Classical.byContradiction
  intro q
  let l := List.range (2^width n m)
  let f := pick n m
  have b (r : Nat) (a : r≤slots n) :
      (l.filter (fun i => decide (f i<r))).length≤r*(2^m-1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have u := ih (by omega)
      have h : (l.filter (fun i => f i==r)).length<2^m :=
        Nat.lt_of_not_ge fun z => q ⟨r,a,z⟩
      rw [split,Nat.succ_mul]
      omega
  have y := b (slots n) (Nat.le_refl _)
  have e : l.filter (fun i => decide (f i<slots n))=l := by
    apply List.filter_eq_self.mpr
    exact fun i _ => decide_eq_true (selected _ _).1
  rw [e,show l.length=slots n*2^m by simp only [l,List.length_range,population]] at y
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (selected [] n).1)) y

theorem membership {r i : Nat} (h : i∈packet n m r) :
    i<2^width n m ∧ dial (bits (width n m) i) n=r := by
  obtain ⟨a,g⟩ := List.mem_filter.mp h
  exact ⟨List.mem_range.mp a,beq_iff_eq.mp g⟩

theorem distinct : ∃r<slots n,∃f : Fin (2^m) → Bits,
    (∀i,(f i).length=width n m ∧ dial (f i) n=r) ∧
    ∀i j,f i=f j → i=j := by
  obtain ⟨r,l,h⟩ := many n m
  let a (i : Fin (2^m)) : Fin (packet n m r).length := ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩
  let b := fun i => (packet n m r).get (a i)
  have u (i : Fin (2^m)) : b i<2^width n m ∧ dial (bits (width n m) (b i)) n=r :=
    membership n m (List.get_mem _ _)
  refine ⟨r,l,fun i => bits (width n m) (b i),fun i => ⟨bitLength _ _,(u i).2⟩,?_⟩
  intro i j e
  have g := bitUnique _ _ _ (u i).1 (u j).1 e
  have v : (packet n m r).Pairwise (·<·) := List.pairwise_lt_range.filter _
  have z (u w : Fin (2^m)) (l : u.val<w.val) : b u<b w :=
    List.pairwise_iff_getElem.mp v _ _ (a u).isLt (a w).isLt l
  rcases Nat.lt_trichotomy i.val j.val with q|q|q
  · exact False.elim ((Nat.ne_of_lt (z i j q)) g)
  · exact Fin.ext q
  exact False.elim ((Nat.ne_of_lt (z j i q)) g.symm)

end Rule30.Watched.Control.Seven.Edge.Sound.Later
