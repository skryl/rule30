import Rule30.FreshNetwork

/-!
A finite family of possible continuations at a cut. The left side
is known. Each step extends a short right prefix by arbitrary bits,
applies the physical update, and checks that all possible outputs
enter the next family after contributing the same leading bits.
-/
namespace Rule30.Rotor.Front
open Ruler

structure Class where
  width : Nat
  count : Nat
  rows : Nat
  deriving DecidableEq

structure Plan where
  extra : Nat
  gain : Nat
  input : Nat
  fixed : Nat
  route : Nat

def mask (n : Nat) := (1 <<< n) - 1
def Class.word (s : Class) (i : Nat) := (s.rows >>> (24*i)) &&& mask s.width
def Class.extend (s : Class) (i : Nat) :=
  s.word (i%s.count) ||| ((i/s.count) <<< s.width)
def Plan.lookup (a : Plan) (i : Nat) := (a.route >>> (8*i)) &&& 255
def E (n : Nat) := n ^^^ (n >>> 1 ||| n >>> 2)
def output (s : Class) (a : Plan) (i : Nat) :=
  E (a.input ||| (s.extend i <<< 2)) &&& mask (s.width+a.extra)

def Valid (s t : Class) (a : Plan) : Prop :=
  s.width+a.extra=t.width+a.gain ∧ a.fixed<2^a.gain ∧ a.input<4 ∧
  ∀ i : Fin (s.count*2^a.extra), a.lookup i<t.count ∧
    output s a i=(a.fixed ||| (t.word (a.lookup i) <<< a.gain))

instance (s t : Class) (a : Plan) : Decidable (Valid s t a) := by unfold Valid; infer_instance

def Fits (x : Row) (j : Int) (n w : Nat) := ∀ i<n, x (j+i)=w.testBit i

def Guard (s : Class) (x : Row) (j : Int) :=
  ∃ i<s.count, Fits x j s.width (s.word i)

def Bond (s : Class) (x y : Row) (j : Int) :=
  (∀ k<j, x k=y k) ∧ Guard s x j ∧ Guard s y j

variable {x y : Row} {j : Int} {m n u v i : Nat} {s t : Class} {a : Plan}

private theorem bits (x : Row) (j : Int) (n : Nat) :
    ∃ v<2^n, Fits x j n v := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,fun i h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨v,hi,h⟩ := ih (j+1)
    have low := Bool.toNat_le (x j)
    refine ⟨2*v+(x j).toNat,by rw [Nat.pow_succ];omega,?_⟩
    intro k hk
    cases k with
    | zero =>
      rw [Nat.testBit_zero,Int.natCast_zero,Int.add_zero]
      apply Bool.eq_iff_iff.mpr
      simp;cases x j <;> simp <;> omega
    | succ k =>
      rw [Nat.testBit_succ,show j+↑(k+1:Nat)=j+1+k by omega,
        show (2*v+(x j).toNat)/2=v by omega]
      exact h _ (by omega)

theorem Fits.join (h : Fits x j m u) (e : Fits x (j+m) n v) (small : u<2^m) :
    Fits x j (m+n) (u ||| (v <<< m)) := by
  intro k hk
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases l : k<m
  · simp [h k l,show ¬k≥m by omega]
  have p := e (k-m) (by omega)
  rw [show j+↑m+↑(k-m:Nat)=j+k by omega] at p
  rw [p,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [show k≥m by omega]

theorem Fits.split (h : Fits x j (m+n) (u ||| (v <<< m))) (small : u<2^m) :
    Fits x j m u ∧ Fits x (j+m) n v := by
  constructor
  · intro k hk
    rw [h _ (by omega),Nat.testBit_or,Nat.testBit_shiftLeft]
    simp [show ¬k≥m by omega]
  intro k hk
  rw [show j+↑m+↑k=j+↑(m+k:Nat) by omega,h _ (by omega),
    Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [show m+k-m=k by omega]

theorem E_bit (u i : Nat) :
    (E u).testBit i=(u.testBit i ^^ (u.testBit (i+1) || u.testBit (i+2))) := by
  rw [E,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.add_comm 1,Nat.add_comm 2]

theorem Fits.next (h : Fits x j (2+n) u) :
    Fits (frame x 1) j n (E u &&& mask n) := by
  intro i hi
  rw [tick,Nat.testBit_and,E_bit,show mask n=Rule30.Plan.Packed.ones n by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true,
    show j+↑i+1=j+↑(i+1:Nat) by omega,show j+↑i+2=j+↑(i+2:Nat) by omega,
    h _ (by omega),h _ (by omega),h _ (by omega)]

theorem Guard.extend (g : Guard s x j) (n : Nat) :
    ∃ k : Fin (s.count*2^n), Fits x j (s.width+n) (s.extend k) := by
  obtain ⟨i,l,e⟩ := g
  obtain ⟨w,h,p⟩ := bits x (j+s.width) n
  have lt : i+s.count*w<s.count*2^n := by
    have z := Nat.mul_le_mul_left s.count h
    rw [Nat.mul_succ] at z;omega
  refine ⟨⟨_,lt⟩,?_⟩
  dsimp only [Class.extend]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt l,Nat.zero_add]
  apply e.join p
  rw [Class.word,mask,Nat.shiftLeft_eq,Nat.one_mul]
  have q : (s.rows >>> (24*i)) &&& (2^s.width-1)≤2^s.width-1 := Nat.and_le_right
  have z : 0<2^s.width := Nat.pow_pos (by decide)
  omega

theorem Valid.step (h : Valid s t a) (g : Guard s x j) (e : Fits x (j-2) 2 a.input) :
    Fits (frame x 1) (j-2) a.gain a.fixed ∧
    Guard t (frame x 1) (j-2+a.gain) := by
  obtain ⟨k,r⟩ := g.extend a.extra
  have p : Fits x (j-2+↑(2:Nat)) (s.width+a.extra) (s.extend k) := by
    rw [show j-2+↑(2:Nat)=j by omega];exact r
  have v : Fits (frame x 1) (j-2) (s.width+a.extra) (output s a k) :=
    (e.join p h.2.2.1).next
  obtain ⟨l,q⟩ := h.2.2.2 k
  rw [q,h.1,Nat.add_comm] at v
  obtain ⟨u,w⟩ := v.split h.2.1
  exact ⟨u,_,l,w⟩

theorem Valid.advance (h : Valid s t a) (e : Bond s x y j)
    (p : Fits x (j-2) 2 a.input) :
    Bond t (frame x 1) (frame y 1) (j-2+a.gain) := by
  obtain ⟨l,u,v⟩ := e
  obtain ⟨f,g⟩ := h.step u p
  obtain ⟨r,w⟩ := h.step v (fun i hi => (l _ (by omega)).symm.trans (p _ hi))
  refine ⟨?_,g,w⟩
  intro k hk
  by_cases a : k<j-2
  · rw [tick,tick,l k (by omega),l _ (by omega),l _ (by omega)]
  have q := (f (k-(j-2)).toNat (by omega)).trans (r _ (by omega)).symm
  rw [show j-2+↑(k-(j-2)).toNat=k by omega] at q
  exact q

end Rule30.Rotor.Front
