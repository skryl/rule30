import Rule30.TrackLyricWestGeneral
import Rule30.TrackLyricPathCM

/-! Arithmetic of the sampling path. Given any fixed positive clock
modulus, a sufficiently large power of two can be moved to an
arbitrarily high exponent without changing its residue. This lets
us match periodic scenes at equal clock phases. -/
namespace Rule30.TrackLyric.West.Cuts
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1100

def shift (p : CTS.Program) := (Queue.data p).length+2-3+1+4

theorem dyadic (p : CTS.Program) : West.period p=2^shift p := by
  change HeadBoundary.power ((Queue.data p).length+2)*2^4=_
  rw [HeadBoundary.power,Nat.mul_comm 2 (2^_),←Nat.pow_succ,←Nat.pow_add]
  rfl

theorem logDiv (t m : Nat) : (t/2^m).log2=t.log2-m := by
  by_cases z : t<2^m
  · rw [Nat.div_eq_of_lt z]
    have := Nat.log2_le_self (n:=0)
    by_cases e : t=0
    · subst t;omega
    have := (Nat.log2_lt e).mpr z
    omega
  have h := Nat.two_pow_pos m
  have a : 1≤t/2^m := (Nat.le_div_iff_mul_le h).mpr (by omega)
  have l : 2^((t/2^m).log2+m)≤t := by
    rw [Nat.pow_add,←Nat.le_div_iff_mul_le h]
    exact (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have r : t<2^((t/2^m).log2+1+m) := by
    rw [Nat.pow_add,←Nat.div_lt_iff_lt_mul h]
    exact Nat.lt_log2_self
  have := (Nat.le_log2 (by omega : t≠0)).mpr l
  have := (Nat.log2_lt (by omega : t≠0)).mpr r
  omega

def back (p : CTS.Program) (n : Nat) : Int := 3+↑(Slots.column p ((n-shift p)/8))

theorem pathEq (p : CTS.Program) (t : Nat) : Slots.path p t=Epoch.path (back p) t := by
  rw [Slots.path,Slots.origin,Slots.epoch,dyadic,logDiv,Epoch.path,back]
  omega

theorem distance (p : CTS.Program) (n : Nat) : back p n≤3+↑(n/8:Nat) := by
  have h : Slots.column p ((n-shift p)/8)≤(n-shift p)/8 := Nat.mod_le _ _
  rw [back]
  omega

theorem slow (p : CTS.Program) : Epoch.slow (back p) := by
  intro k
  exact ⟨k.toNat+12,fun n l => by have := distance p n;omega⟩

def recurs (m k : Nat) := ∀l : Nat,∃e,k≤e ∧ l≤e ∧ 2^k%m=2^e%m

theorem recurring {m : Nat} (h : 0<m) : ∃k,k<m ∧ recurs m k := by
  obtain ⟨k,j,g,a,d⟩ := Cascade.duplicate m (fun i => 2^i%m) (fun _ => Nat.mod_lt _ h)
  refine ⟨k,by omega,?_⟩
  intro l
  induction l with
  | zero => exact ⟨k,Nat.le_refl _,Nat.zero_le _,rfl⟩
  | succ l ih =>
    obtain ⟨e,x,y,b⟩ := ih
    refine ⟨e+(j-k),by omega,by omega,?_⟩
    rw [Nat.pow_add,Nat.mul_mod,←b,←Nat.mul_mod,←Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt g)]
    exact d

/-- At large enough powers the difference can be realized in either
direction by adding multiples of the clock. -/
theorem offsets {m k : Nat} (h : 0<m) (c : recurs m k) (l : Nat) :
    ∃b r s,2^l*b=2^k+m*r ∧ m*s=2^k+2^l*(b*(m-1)) := by
  obtain ⟨e,a,n,d⟩ := c l
  have v : 2^k≤2^e := Nat.pow_le_pow_right (by decide) a
  have g := Nat.mod_add_div (2^k) m
  have j := Nat.mod_add_div (2^e) m
  let r := 2^e/m-2^k/m
  have b : 2^e=2^k+m*r := by
    rw [show m*r=m*(2^e/m)-m*(2^k/m) from Nat.mul_sub ..]
    omega
  have x : r≤2^e := by have := Nat.le_mul_of_pos_left r h;omega
  refine ⟨2^(e-l),r,2^e-r,?_,?_⟩
  · rw [←Nat.pow_add,Nat.add_sub_of_le n,b]
  rw [Nat.mul_sub,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le n,
    Nat.mul_sub (2^e) m 1,Nat.mul_one,Nat.mul_comm m (2^e)]
  have := Nat.le_mul_of_pos_right (2^e) h
  omega

theorem align {m k : Nat} (h : 0<m) (c : recurs m k) (l a b t : Nat) :
    ∃i j,2^k*a+t+2^l*i=2^k*b+(t+m*j) := by
  obtain ⟨d,r,s,x,y⟩ := offsets h c l
  refine ⟨d*b+d*(m-1)*a,r*b+s*a,?_⟩
  rw [Nat.mul_add (2^l),Nat.mul_add m,←Nat.mul_assoc (2^l) d,
    ←Nat.mul_assoc (2^l) (d*(m-1)),←Nat.mul_assoc m,←Nat.mul_assoc m,
    x,y,Nat.add_mul,Nat.add_mul]
  omega

theorem matchClock {m k : Nat} (h : 0<m) (c : recurs m k) (l n a b t : Nat)
    (large : l+m≤n) : ∃u,u.log2=n ∧ u%m=t%m ∧ ∃i j,2^k*a+t+2^l*i=2^k*b+u+2^l*j := by
  obtain ⟨i,d,a1⟩ := align h c l a b t
  have pos := Nat.mul_pos h (Nat.two_pow_pos l)
  have bound : m*2^l≤2^n := by
    have f : m≤2^m := Nat.le_of_lt Nat.lt_two_pow_self
    apply Nat.le_trans (Nat.mul_le_mul_right _ f)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨v,q,r,s,y⟩ := Epoch.matchTime (m*2^l) (t+m*d) (2^n) pos
  have e : (2^n+v).log2=n := by
    have z := Nat.two_pow_pos n
    have lower := (Nat.le_log2 (show 2^n+v≠0 by omega)).mpr (Nat.le_add_right (2^n) v)
    have upper : (2^n+v).log2<n+1 :=
      (Nat.log2_lt (by omega)).mpr (by rw [Nat.pow_succ];omega)
    omega
  refine ⟨_,e,?_,i+m*r,m*s,?_⟩
  · rw [Nat.mul_assoc,Nat.mul_assoc] at y
    have g := congrArg (fun x => x%m) y
    dsimp only at g
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
    exact g.symm
  rw [Nat.mul_add,←Nat.mul_assoc (2^l) m,←Nat.mul_assoc (2^l) m,Nat.mul_comm (2^l) m]
  omega

end Rule30.TrackLyric.West.Cuts
