import Rule30.PentaTollEastStrikeGridFifoCadenceCompact

/-! A single input-independent path. Multiples of three carry startup
data. At other times the relative ray is constant on long dyadic
blocks. Every fixed ray is visited on every dyadic time residue after
any prescribed cutoff. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1000

def index (j : Int) : Nat := if 0≤j then 2*j.toNat else 2*(-j).toNat+1
def ray (k : Nat) : Int := if k%2=0 then ↑(k/2) else -↑(k/2)
def axis (t : Nat) := ray (t.log2-2^t.log2.log2)
def cell (k : Nat) := 6*k*k

def site (t : Nat) : Int :=
  if t%3=0 then 8+↑(cell (t/3))+↑t else axis t+↑t

def trace (x : Row) (t : Nat) := run x t (site t)

theorem invert (j : Int) : ray (index j)=j := by
  rw [ray,index]
  split <;> split <;> omega

theorem header (k : Nat) : site (3*k)=8+↑(cell k)+↑(3*k:Nat) := by
  rw [site,if_pos (by omega),show 3*k/3=k by omega]

theorem logarithm {a b : Nat} (h : b<2^a) : (2^a+b).log2=a := by
  have e : 2^a+b≠0 := by omega
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr (by rw [Nat.pow_succ];omega))
  exact (Nat.le_log2 e).mpr (by omega)

theorem nonzero (n : Nat) : 2^n%3≠0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,Nat.mod_eq_of_lt (show 2<3 by decide)]
    omega

/-- Time scale and dyadic block for a required residue. -/
def exponent (j : Int) (e s cut : Nat) := (index j+e+s.log2+cut.log2+4).log2+1
def block (j : Int) (e s cut : Nat) := 2^exponent j e s cut + index j
def scheduled (j : Int) (e s cut : Nat) :=
  let t := 2^block j e s cut + s
  if t%3=0 then t+2^e else t

theorem early (j : Int) (e s cut : Nat) :
    index j+e+s.log2+cut.log2+4<2^exponent j e s cut := Nat.lt_log2_self

theorem planning (j : Int) (e s cut : Nat) :
    let t := scheduled j e s cut
    cut<t ∧ site t=j+↑t ∧ ∃v,t=s+2^e*v := by
  let q := block j e s cut
  have f := early j e s cut
  have b : e+1≤q := by unfold q block;omega
  have c : s.log2+1+1≤q := by unfold q block;omega
  have l : cut<2^q := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold q block;omega))
  have a : s+2^e<2^q := by
    have r : s<2^(s.log2+1) := Nat.lt_log2_self
    have g := Nat.pow_le_pow_right (by decide : 0<2) c
    have h := Nat.pow_le_pow_right (by decide : 0<2) b
    rw [Nat.pow_succ] at g h
    omega
  have g : q.log2=exponent j e s cut := logarithm (by omega)
  have k : ∀y,y<2^q → axis (2^q+y)=j := by
    intro y u
    rw [axis,logarithm u,g,show q-2^exponent j e s cut=index j by unfold q block;omega,invert]
  obtain ⟨v,t⟩ := Nat.pow_dvd_pow 2 (show e≤q by omega)
  change cut<(if (2^q+s)%3=0 then 2^q+s+2^e else 2^q+s) ∧ _
  dsimp only [scheduled]
  change _ ∧ site (if (2^q+s)%3=0 then 2^q+s+2^e else 2^q+s)=_ ∧ _
  by_cases h : (2^q+s)%3=0
  · have o : (2^q+s+2^e)%3≠0 := by have := nonzero e;omega
    simp only [show block j e s cut=q from rfl,h,if_true]
    refine ⟨ Nat.lt_of_lt_of_le l (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),?_,v+1,by rw [Nat.mul_succ,←t];omega⟩
    rw [site,if_neg o,Nat.add_assoc,k _ a]
  simp only [show block j e s cut=q from rfl,if_neg h]
  refine ⟨by omega,?_,v,by omega⟩
  rw [site,if_neg h,k s (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) a)]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
