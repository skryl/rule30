import Rule30.Quad.WaveWall
import Rule30.Quad.WaveTrack

/-! The upper half returns after 1,024 ticks. The remote left
tail moves by a nonzero residue modulo 17 at every power-of-two
multiple of this period. The first changed ray therefore exists
at every precision. Its position is found by a bounded scan. -/
namespace Rule30.Quad.Wave
open Ruler

structure Tape where
  row : Row
  width : Nat
  left : Left row width
  high : Fixed row (-1) 1024

def period (i : Nat) := 1024*2^i

theorem period_next (i : Nat) : period (i+1)=period i+period i := by
  rw [period,period,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem period_min (i : Nat) : 1024≤period i := by
  have a : 0<2^i := Nat.pow_pos (by decide)
  unfold period;omega

private theorem nonzero (i : Nat) : (12*↑(128*2^i:Nat):Int)%17≠0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Int.natCast_mul]
    omega

private theorem mismatch (k : Fin 17) (h : 0<k.val) :
    ∃ d : Fin 17, wall (↑d.val+↑k.val)≠wall ↑d.val := by
  let d : Fin 17 := if wall ↑k.val then 0 else if k.val=5 then 2 else if k.val=9 then 3 else 1
  refine ⟨d,?_⟩
  unfold d
  decide +revert +kernel

namespace Tape
variable (e : Tape)

def bound (i : Nat) := 17*(e.width+17+2*period i)

theorem difference (i : Nat) :
    ∃ d≤e.bound i,frame e.row (period i) (-1-↑d)≠e.row (-1-↑d) := by
  let r : Int := 12*↑(128*2^i:Nat)
  let k : Fin 17 := ⟨(r%17).toNat,by omega⟩
  have ne : r%17≠0 := nonzero i
  obtain ⟨a,g⟩ := mismatch k (by simp only [k];omega)
  let j : Int := -↑(e.bound i)+↑a.val
  have z : j+2*↑(period i)< -(e.width:Int) := by unfold j bound;omega
  refine ⟨(-1-j).toNat,by unfold j;omega,?_⟩
  rw [show -1-↑(-1-j).toNat=j by omega,
    e.left.local _ _ z,e.left _ (by omega),
    show period i=8*(128*2^i) by unfold period;omega,wall_advance]
  have m : j%17=(↑a.val:Int)%17 := by unfold j bound;omega
  rw [wall_eq (b:=↑a.val+↑k.val) (by change (j+r)%17=_;simp only [k];omega),
    wall_eq (a:=j) m]
  exact g

def diff (i d : Nat) := frame e.row (period i) (-1-↑d) ^^ e.row (-1-↑d)

def depth (i : Nat) := Odometer.first (e.diff i) (e.bound i)

def tap (i : Nat) := (-1:Int)-↑(e.depth i)

theorem edge (i : Nat) : Edge e.row (e.tap i) (period i) := by
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (e.diff i) (e.bound i)
  constructor
  · intro eq
    obtain ⟨d,le,bad⟩ := e.difference i
    have f : e.diff i (e.depth i)=false := by
      change (frame e.row (period i) (e.tap i) ^^ e.row (e.tap i))=false
      rw [eq,Bool.xor_self]
    have h : e.depth i=e.bound i := last f
    by_cases lo : d<e.depth i
    · have v := prior d lo
      simp [diff,Odometer.blank] at v
      exact bad v
    have a : d=e.depth i := by omega
    rw [a] at bad
    exact bad eq
  intro j hj
  by_cases a : -1<j
  · exact e.high.repeat (2^i) j a
  have h := prior (-1-j).toNat (by unfold tap depth at hj;omega)
  rw [diff,show -1-↑(-1-j).toNat=j by omega] at h
  simpa [Odometer.blank] using h

theorem grows (i : Nat) : e.tap (i+1)<e.tap i := by
  have v := (e.edge i).fixed.lower 1
  have u := e.edge (i+1)
  rw [period_next,←Nat.mul_two] at u
  by_cases bad : e.tap i≤e.tap (i+1)
  · exact False.elim (u.1 (v _ (by omega)))
  omega

theorem below (i : Nat) : e.tap i≤ -1-↑i := by
  induction i with
  | zero => unfold tap;omega
  | succ i ih => have := e.grows i;omega

theorem remote {i : Nat} (h : e.width+756≤i) : e.tap i+756< -(e.width:Int) := by
  have := e.below i
  omega

theorem active {i : Nat} (h : e.width+756≤i) :
    Track (frame e.row (delay (e.tap i))) (e.tap i) .far (period i) :=
  ⟨e.left.active (e.remote h),(e.edge i).shift _,Nat.le_trans (by decide) (period_min i)⟩

end Tape
end Rule30.Quad.Wave
