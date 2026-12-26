import Rule30.SuccinctComplexPhases
import Rule30.SuccinctComplexCost

/-!
An unconditional obstruction to merging two raw repetition sheets.
The enable and data tracks each have a single short period, of lengths
p and p+1 records. A single tree printing their exact combined row
needs a number of code bits at least proportional to p.
-/
namespace Rule30.Succinct.Complex.Windows
set_option maxHeartbeats 3300000
set_option Elab.async false

def burst (p q : Nat) := Word.copies (3*q) (.join (.lit [true]) (.zeros (p-1)))

theorem width (p q : Nat) (l : 0<p) : (burst p q).width=3*(p*q) := by
  have h : (Word.join (.lit [true]) (.zeros (p-1))).width=p := by
    simp only [Word.width,Word.zeros,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
    omega
  rw [burst,Word.width,h,Nat.mul_assoc,Nat.mul_comm q p]

theorem seen (p q i : Nat) (l : 0<p) (e : i<(burst p q).width) :
    (burst p q).bit i=true ↔ p ∣ i := by
  let z := Word.join (.lit [true]) (.zeros (p-1))
  have h : z.width=p := by
    simp only [z,Word.width,Word.zeros,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
    omega
  change (Word.copies (3*q) z).bit i=true ↔ _
  rw [Word.copies_bit _ _ _ e,h]
  by_cases d : p ∣ i
  · rw [Nat.mod_eq_zero_of_dvd d];exact iff_of_true rfl d
  have t : 1≤i%p := by
    apply Classical.byContradiction
    intro x
    exact d (Nat.dvd_of_mod_eq_zero (by omega))
  have g : z.bit (i%p)=false := by
    rw [show i%p=1+(i%p-1) by omega]
    change (Word.join (.lit [true]) (.zeros (p-1))).bit
      ((Word.lit [true]).width+(i%p-1))=_
    rw [late,Word.bit,Word.exact_lookup,Word.zeros_expand]
    by_cases y : i%p-1<p-1 <;> simp [List.getElem?_replicate,y]
  rw [g]
  exact iff_of_false (by decide) d

theorem coincide (p r q i j : Nat) (a : 0<p) (b : p<2*q)
    (c : i+2*q≤(burst p r).width)
    (d : j+2*q≤(burst p r).width)
    (e : ∀k<2*q,(burst p r).bit (i+k)=(burst p r).bit (j+k)) :
    p ∣ j-i := by
  let k := p-i%p
  have l : k<2*q := by unfold k;omega
  have factor : p ∣ i+k := by
    have h := Nat.mod_lt i a
    exact ⟨i/p+1,by rw [Nat.mul_succ];have := Nat.mod_add_div i p;unfold k;omega⟩
  have s := (seen p r (i+k) a (by omega)).mpr factor
  rw [e k l] at s
  have t := (seen p r (j+k) a (by omega)).mp s
  rw [show j-i=j+k-(i+k) by omega]
  exact Nat.dvd_sub t factor

theorem unique (p i j : Nat) (a : 0<p) (b : i<j) (d : j<p*(p+1))
    (x : p ∣ j-i) (y : p+1 ∣ j-i) : False := by
  obtain ⟨k,e⟩ := x
  have t := (Nat.mul_lt_mul_left a).mp (by omega : p*k<p*(p+1))
  have s := Nat.dvd_sub (Nat.dvd_mul_right (p+1) k) y
  rw [e,Nat.succ_mul,Nat.add_sub_cancel_left] at s
  have u : 0<k := by
    apply Classical.byContradiction
    intro z
    rw [show k=0 by omega,Nat.mul_zero] at e
    omega
  exact Nat.not_le_of_gt t (Nat.le_of_dvd u s)

theorem lower (p : Nat) (a : 0<p) (w : Word)
    (z : Merges (burst p (p+1)) (burst (p+1) p) w) :
    p≤191720*w.code.length := by
  let q := p+1
  let u := burst p q
  let v := burst q p
  have b : 0<q := by omega
  have h : u.width=3*(p*q) := width p q a
  have f : u.width=v.width := by rw [h,show v=burst q p from rfl,width _ _ b,Nat.mul_comm q p]
  have g := Nat.le_mul_of_pos_left q a
  let start := fun i => w.width-36-95860*(i+2*q)
  have m := (physical u v w f z).1
  unfold Sheet.span at m
  have r : ∀i<p*q,start i+191720*q≤w.width := by intro i l;unfold start;omega
  have c : p*q≤191720*q*w.code.length := by
    apply bound w _ _ (by omega) start r
    intro i j l t same
    have ci : i+2*q≤u.width := by omega
    have cj : j+2*q≤u.width := by omega
    have y := agrees u v w f z i j q ci cj start (fun _ => rfl) same
    exact unique p i j a l t
      (coincide p q q i j a (by omega) ci cj (fun k e => y k e false))
      (coincide q p q i j b (by omega) (by rw [←f];omega) (by rw [←f];omega)
        (fun k e => y k e true))
  rw [Nat.mul_assoc,Nat.mul_comm q w.code.length,←Nat.mul_assoc] at c
  exact Nat.le_of_mul_le_mul_right c b

theorem burstCost (p q m : Nat) (a : p≤2^m+1) (b : q≤2^m+1) :
    (burst p q).code.length≤30+4*m := by
  have u := Nat.two_pow_pos m
  have h := Nor.logBound (show p-1≤2^m by omega)
  have g := Nor.logBound (show 3*q≤2^(m+3) by
    rw [Nat.pow_add,show 2^3=8 by decide];have := Nat.two_pow_pos m;omega)
  rw [burst,Nor.copiesCost,Nor.joinCost,Nor.zerosCost,Word.code,List.length_cons,
    List.length_cons,List.length_append,List.length_cons,List.length_nil,number_length,
    show (0+1:Nat).log2=0 from Nat.log2_two_pow (n:=0)]
  omega

theorem separation (m : Nat) :
    let p := 2^m
    let u := burst p (p+1)
    let v := burst (p+1) p
    u.width=v.width ∧
    (Sheet.code (Sheet.sheet true u) (Sheet.sheet false v)).length≤
      287580*(60+8*m)+19360 ∧
    ∀w,Merges u v w → 2^m≤191720*w.code.length := by
  dsimp only
  have h := Nat.two_pow_pos m
  refine ⟨?_,?_,fun w z => lower _ h w z⟩
  · rw [width _ _ h,width _ _ (by omega),Nat.mul_comm (2^m+1) (2^m)]
  apply Nat.le_trans (Sheet.linear _ _)
  have a := burstCost (2^m) (2^m+1) m (by omega) (by omega)
  have b := burstCost (2^m+1) (2^m) m (by omega) (by omega)
  omega

end Rule30.Succinct.Complex.Windows
