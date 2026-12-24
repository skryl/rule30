import Rule30.Ruler

/-! A feed is blank outside a grid of positive period. At each
positive grid point the packet depends on a finite phase of the
dyadic valuation and whether its odd factor is one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

structure Feed (α : Type) (c : Nat) where
  stream : Nat → α
  base : Nat
  positive : 0<base
  phase : Nat → Fin c
  spin : Fin c → Fin c
  spins : ∀i,phase (i+1)=spin (phase i)
  mark : Fin c → Bool → α
  blank : α
  dark : ∀t,¬base∣t → stream t=blank
  lit : ∀i d,stream (base*2^i*(2*d+1))=mark (phase i) (decide (d=0))

variable {α : Type} {c : Nat} (F : Feed α c)

def edge (i : Nat) := F.base*2^i

theorem tall (i : Nat) : 2^i≤edge F i := Nat.le_mul_of_pos_left _ F.positive

theorem pos (i : Nat) : 0<edge F i := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (tall F i)

theorem double (i : Nat) : edge F (i+1)=edge F i*2 := by
  rw [edge,edge,Nat.pow_succ,Nat.mul_assoc]

theorem indexed {i j : Nat} (h : i≤j) : edge F i∣edge F j :=
  Nat.mul_dvd_mul_left F.base (Nat.pow_dvd_pow _ h)

theorem record (i : Nat) : F.stream (edge F i)=F.mark (F.phase i) true := by
  simpa [edge] using F.lit i 0

theorem middle (i : Nat) :
    F.stream (edge F (i+1)+edge F i)=F.mark (F.phase i) false := by
  rw [double,show edge F i*2+edge F i=edge F i*(2*1+1) by omega]
  exact F.lit i 1

theorem later (i k x : Nat) (g : edge F (i+1)∣x) (h : 0<x) :
    F.stream (x+edge F i*(2*k+1))=F.mark (F.phase i) false := by
  obtain ⟨a,f⟩ := g
  have l : a≠0 := by intro z;rw [z,Nat.mul_zero] at f;omega
  have e : x+edge F i*(2*k+1)=edge F i*(2*(a+k)+1) := by
    rw [f,double,Nat.mul_assoc,←Nat.mul_add]
    congr 1;omega
  rw [e,edge,F.lit,decide_eq_false (by omega)]

theorem copy (j x y d : Nat) (a : edge F j∣x) (b : edge F j∣y)
    (h : 0<x) (g : 0<y) (u : 0<d) (v : d<edge F j) :
    F.stream (x+d)=F.stream (y+d) := by
  by_cases l : F.base∣d
  · obtain ⟨m,e⟩ := l
    have f : 0<m := by
      by_cases z : m=0
      · rw [z,Nat.mul_zero] at e;omega
      omega
    obtain ⟨i,k,r⟩ := Ruler.decompose m f
    have s : d=edge F i*(2*k+1) := by rw [edge,Nat.mul_assoc,←r,e]
    have q : edge F i≤d := s ▸ Nat.le_mul_of_pos_right _ (by omega)
    have z : i+1≤j := Nat.lt_of_not_ge fun t => by
      have := Nat.le_of_dvd (pos F i) (indexed F t);omega
    rw [s,later F i k x (Nat.dvd_trans (indexed F z) a) h,
      later F i k y (Nat.dvd_trans (indexed F z) b) g]
  have no (m : Nat) (r : edge F j∣m) : F.stream (m+d)=F.blank := by
    apply F.dark
    exact fun e => l ((Nat.dvd_add_iff_right (Nat.dvd_trans
      (Nat.dvd_mul_right F.base (2^j)) r)).mpr e)
  rw [no x a,no y b]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
