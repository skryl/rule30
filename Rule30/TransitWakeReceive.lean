import Rule30.TransitWakeSource
import Rule30.TransitWakeRead
import Rule30.TransitWestDeep

/-!
A decision about a pair of live phases can become a bit of the
unbounded protected register. Its lower initial word is independent.
The two decisions remain opposite at every intervening tick and
are recovered in their original orientation at the same fixed site
in the moving frame. A stationary pair can distinguish their traces
arbitrarily late, using an external buffer.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Ruler (frame)
open Arithmetic (Tape)
open West (Test First index side read)

variable {x y z : Row} {b c : Bool} {n i t T : Nat} {v : Tape} {d : Int}

theorem Written.delta (h : Written x n i v b) (g : Written y n i v c) (t : Nat) :
    (ray x t (site i) ^^ ray y t (site i))=(b ^^ c) := by
  have eq : Agree (site i-1) x y :=
    fun j lt => (h.lower _ lt).trans (g.lower _ lt).symm
  rw [g.rail.delta eq,h.value,g.value]

theorem Written.remember (h : Written x n i v b) (k : Nat) :
    ray x (clock i*2*k) (site i)=b :=
  (h.rail.double.multiple k _ (Int.le_refl _)).trans h.value

theorem Written.control (h : Written x n i v b) (t : Nat) (late : clock i<t) :
    ray x (t+1) (site i+2)= !ray x t (site i) ∧
      ray x (t+2) (site i+3)=(ray x t (site i) && !ray x (t+1) (site i+3)) := by
  obtain a := h.rail.arm t late
  have l := a.copy 0
  have r := a.control 0
  rw [start,← Carrier.add] at l
  rw [start,← Carrier.add,← Carrier.add] at r
  exact ⟨l,r⟩

theorem Written.read (h : Written x n i v b) (g : Written y n i v c)
    (ne : b≠c) (crossed : site i≤d+t) :
    ∃ k, k≤(d+t-site i).toNat ∧ window x d t k≠window y d t k := by
  apply Classical.byContradiction
  intro never
  have eq : ∀ k, k≤(d+t-site i).toNat → window x d t k=window y d t k :=
    fun k l => Classical.byContradiction fun f => never ⟨k,l,f⟩
  have a := inspect.finite eq
  rw [inspect.ray _ crossed,inspect.ray _ crossed] at a
  have p := h.delta g t
  rw [a,Bool.xor_self] at p
  exact ne ((show ∀ u v : Bool, false=(u ^^ v) → u=v by decide) _ _ p)

def decidePair (x y : Row) (d : Int) (n i : Nat) (v : Tape) :=
  let f := side x y d n
  machine x d n f i v [(read x d n f,6)]

def release (x y : Row) (d : Int) (n i : Nat) (v : Tape) (data : Row) :=
  ray (decidePair x y d n i v data) (n+23)

theorem decision (h : First x y d n) (i : Nat) (v : Tape) :
    Written (release x y d n i v x) n i v false ∧
      Written (release x y d n i v y) n i v true := by
  let f := side x y d n
  obtain ⟨a,b,u⟩ := h.site
  have eq (q r : Bool) : West.Gates.result [(q,6)] r=(q ^^ r) := by decide +revert
  have diff : (read x d n f ^^ read y d n f)=true :=
    (show ∀ u v : Bool, u≠v → (u ^^ v)=true by decide) _ _ u
  have left := captured (x:=x) (fun _ _ => rfl) a i v [(read x d n f,6)]
  have right := captured h.prior b i v [(read x d n f,6)]
  dsimp only at left right
  rw [eq,Bool.xor_self] at left
  rw [eq,diff] at right
  exact ⟨left,right⟩

theorem deep {a b : Int} (e : Center.Edge x a) (blank : ∀ j>b, x j=false) :
    ∃ r, Front.Rays x 1 r ∧ ∀ k, ∃ u w, u<w ∧ w<2^(2*k+1) ∧
      let l := frame x u
      let y := frame x w
      let d := r (2*k)
      let n := index l y d (2^(2*k+1))
      West.Match l y d (2*k) ∧ k≤n ∧ ∀ i v,
        Written (release l y d n i v l) n i v false ∧
        Written (release l y d n i v y) n i v true := by
  obtain ⟨r,f,h⟩ := West.unbounded e blank
  refine ⟨r,f,fun k => ?_⟩
  obtain ⟨u,w,l,a,b,p,g⟩ := h k
  exact ⟨u,w,l,a,b,g,decision p.first⟩

end Rule30.Transit.Wake
