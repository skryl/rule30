import Rule30.CompassGrowthCounterFreshSwitch

/-!
A finite row carries its own geometric header. The occupied width
in the moving frame determines its launch radix and three digits.
They give the program label, total register size and active address.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Scale.Fresh (Ready)

structure Header where
  prior : Nat
  label : Nat
  total : Nat
  distance : Nat
  deriving DecidableEq, Repr

def Header.ray (h : Header) : Int := -↑h.prior-↑h.distance
def level (k m : Nat) := max (2*m+4) (k.log2+1)
def pulse (k w m : Nat) := 2^(w+level k m)
def radix (k w m : Nat) := 2*pulse k w m

theorem payload_fit (k w m : Nat) : k<pulse k w m := by
  by_cases z : k=0
  · rw [z]
    exact Nat.two_pow_pos _
  apply (Nat.log2_lt z).mp
  unfold level
  omega

def pack (b q m d : Nat) := b*(b*(b+q)+m)+d

def header (k width : Nat) : Header :=
  let l := width.log2/4
  let b := 2^l
  let h := width/(2*b)
  let m := (h/b)%b
  ⟨l-1-level k m,(h/b/b)%b,m,h%b⟩

theorem pack_size {b q m d : Nat} (p : q<b) (u : m<b) (v : d<b) :
    b^3≤pack b q m d ∧ pack b q m d<2*b^3 := by
  have one (x a : Nat) (h : x<b) :
      b*a≤b*(a+x) ∧ b*(a+x)<b*(a+b) :=
    ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩
  have k (x y : Nat) (l : x<b) (r : y<2*b) : b*y+x<2*(b*b) := by
    have e : b*(y+1)≤b*(b+b) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at e
    omega
  have t := k m (b+q) u (by omega)
  have g : b*b≤b*(b+q)+m := Nat.le_trans (one q b p).1 (Nat.le_add_right _ _)
  have e : b*(b*(b+q)+m+1)≤b*(b*b+b*b) := Nat.mul_le_mul_left _ (by omega)
  have a := Nat.mul_le_mul_left b g
  rw [Nat.mul_add _ _ 1,Nat.mul_one,Nat.mul_add b (b*b) (b*b)] at e
  have f : b^3=b*(b*b) := by rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm (b*b)]
  rw [pack,f]
  omega

theorem locate {w a b q m d h : Nat} (e : b=2^a) (p : q<b) (u : m<b) (v : d<b)
    (l : h<2*b) (s : w=2*b*pack b q m d+h) :
    w.log2/4=a ∧ w/(2*b)=pack b q m d := by
  have g := pack_size p u v
  have r : 2*b*b^3=2^(a*4+1) := by
    rw [Nat.pow_succ 2 (a*4),Nat.pow_mul,←e,
      show b^4=b*b^3 by rw [Nat.pow_succ b 3,Nat.mul_comm (b^3) b]]
    rw [Nat.mul_assoc,Nat.mul_comm 2]
  have o : 2*b*(2*b^3)=2^(a*4+1+1) := by
    rw [Nat.pow_succ 2 (a*4+1),←r,Nat.mul_left_comm (2*b) 2,Nat.mul_comm 2]
  have t : 2^(a*4+1)≤w := by
    rw [←r,s]
    exact Nat.le_trans (Nat.mul_le_mul_left _ g.1) (Nat.le_add_right _ _)
  have f : w<2^(a*4+1+1) := by
    rw [←o,s]
    have j := Nat.mul_le_mul_left (2*b) g.2
    rw [Nat.mul_succ] at j
    omega
  have z : w≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) t)
  have i := (Nat.le_log2 z).mpr t
  have j := (Nat.log2_lt z).mpr f
  exact ⟨by omega,by rw [s,Nat.mul_add_div (by omega),Nat.div_eq_of_lt l,Nat.add_zero]⟩

theorem unpack {k w q m d a : Nat} (p : q≤k) (v : d<radix k w m) (r : a<pulse k w m) :
    let b := radix k w m
    let t := b*pack b q m d+a
    header k (w+2*t)=⟨w,q,m,d⟩ := by
  let b := radix k w m
  let n := w+level k m
  have e : b=2^(n+1) := by rw [Nat.pow_succ,Nat.mul_comm];rfl
  have l : n<2^n := Nat.lt_two_pow_self
  have j : m≤n ∧ w≤n := by unfold n level;omega
  have fit : k<2^n := payload_fit k w m
  have b2 : b=2*2^n := rfl
  have u : m<b := by omega
  have g : q<b := by omega
  change a<2^n at r
  let t := b*pack b q m d+a
  have f : w+2*t=2*b*pack b q m d+(w+2*a) := by
    rw [Nat.mul_assoc 2 b]
    unfold t
    omega
  obtain ⟨z,i⟩ := locate e g u v (show w+2*a<2*b by omega) f
  have positive : 0<b := by omega
  change d<b at v
  change header k (w+2*t)=_
  rw [header,z,←e,i,pack]
  simp only [Nat.mul_add_div positive,Nat.mul_add_mod,Nat.div_eq_of_lt v,
    Nat.mod_eq_of_lt v,Nat.div_eq_of_lt u,Nat.mod_eq_of_lt u,Nat.add_zero,
    Nat.add_mod_left,Nat.mod_eq_of_lt g]
  congr 1
  unfold n
  omega

/-- Derive the occupied width from any sufficiently large crop. -/
def measure (z : Row) (bound : Nat) :=
  bound-Odometer.first (fun i => z (-(bound:Int)+↑i)) bound

theorem measured {z : Row} {w b : Nat} (g : Ready z (-(w:Int))) (h : w≤b) :
    measure z b=w := by
  have e : Odometer.first (fun i => z (-(b:Int)+↑i)) b=b-w := by
    apply Tally.found (by omega)
    · rw [show -(b:Int)+↑(b-w:Nat)= -(w:Int) by omega];exact g.edge.1
    intro i l
    exact g.edge.2 _ (by omega)
  rw [measure,e];omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
