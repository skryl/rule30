import Rule30.CompassBellApertureSevenSoundParitySim

/-! Strictly above the common tap ray every literal starting
rank is still distinguishable, at any common physical time.
Only the rank varies there when the data word varies. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

def master (k : Nat) := ForwardLoom.Lens.stretch (basis k).ref 433 0
def displacement (k : Nat) := (master k).tap (site k)-origin k

private theorem advance {x y : Row} {t : Nat} {a : Int}
    (h : ∀j>a,Ruler.frame x t j=Ruler.frame y t j) (u : Nat) (l : t≤u) :
    ∀j>a,Ruler.frame x u j=Ruler.frame y u j := by
  rw [←Nat.add_sub_of_le l,Ruler.add,Ruler.add y t]
  have g : ∀j≥a+1,Ruler.frame x t j=Ruler.frame y t j := fun j v => h j (by omega)
  exact fun j v => Ruler.same g _ j (by omega)

private theorem matching (c : Fast.Clock) {u v j t : Nat}
    (a : ∀i>c.tap j,Ruler.frame (c.row u) t i=Ruler.frame (c.row v) t i) :
    u%2^j=v%2^j := by
  have y := advance a (c.P*t) (Nat.le_mul_of_pos_left _ c.positive)
  have z : (u+t)%2^j=(v+t)%2^j := by
    rw [←c.residue,c.band,c.add,c.add v]
    exact fun i l _ => y i l
  rw [Nat.add_comm u,Nat.add_comm v] at z
  exact Later.cancel (Nat.two_pow_pos _) z

namespace Final
variable {x y : Bits} {a b : Bool} (hx : Final x a) (hy : Final y b)
include hx

theorem above (t : Nat) (i : Int) (l : origin (visits x)≤i) :
    Ruler.frame (physical x) t i=
    Ruler.frame ((master (visits x)).row (entry x)) t (i+displacement (visits x)) := by
  have z := hx.fixed
  rw [tap] at z
  let q := feed x
  have e : q.shift-533*↑(offset x)=displacement (visits x) := by
    rw [displacement,master,ForwardLoom.Lens.tap,←z,Shell.Feed.shift]
    change (basis (visits x)).ref.tap (site (visits x))-(feed x).ray-_=_
    omega
  have g := q.trace t (i-533*↑(offset x)) (by unfold q;omega)
  rw [physical,translated,view,g,←e,show i-533*↑(offset x)+q.shift=i+(q.shift-533*↑(offset x)) by omega,
    master,ForwardLoom.Lens.row]
  rfl

theorem short : entry x<2^site (visits x) := by
  have a : entry x≤2^(3*visits x) := by
    apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range _ _).2
    apply Nat.pow_le_pow_right (by decide)
    have := hx.full
    unfold Rotor.Front.Pair.Compass.Queue.limit
    omega
  rw [site,Nat.pow_succ]
  have := Nat.two_pow_pos (3*visits x)
  omega

theorem timingLaw : first x+2210*stages x=Shell.date (period*upper (visits x)) 0 := by
  have e := Frame.timing hx.fits 0
  rw [Nat.add_zero] at e
  exact e

include hy

omit hx hy in
private theorem recoverEntry (e : entry x=entry y) : x=y := by
  apply (Fast.comparison 0 _ _).mp
  unfold entry at e
  rw [e]

theorem readback (k : visits x=visits y) {t : Nat}
    (h : ∀i>origin (visits x),Ruler.frame (physical x) t i=Ruler.frame (physical y) t i) :
    x=y := by
  apply recoverEntry
  rw [←Nat.mod_eq_of_lt hx.short,←Nat.mod_eq_of_lt hy.short,←k]
  apply matching (t:=t) (master (visits x))
  intro i l
  let j := i-displacement (visits x)
  have m : origin (visits x)<j := by unfold j displacement;omega
  have u := hx.above t j (by omega)
  have v := hy.above t j (by rw [←k];omega)
  rw [←k] at v
  have r := h j m
  rw [u,v,show j+displacement (visits x)=i by unfold j;omega] at r
  exact r

theorem unique (k : visits x=visits y) (h : time x=time y ∨ first x=first y) : x=y := by
  have z : time x=time y := by
    rcases h with h|h
    · exact h
    have u := hx.fits
    have v := hx.timingLaw
    rw [k] at u v
    have a := hy.fits
    have b := hy.timingLaw
    omega
  have u : age x=age y := Nat.eq_of_mul_eq_mul_left positive z
  have a1 := hx.date
  have b1 := hy.date
  have r := hx.short
  have s := hy.short
  rw [k] at a1 r
  rw [site,Nat.pow_succ] at r s
  have p : 0<entry x := (Rotor.Front.Pair.Compass.Queue.range _ _).1
  have q : 0<entry y := (Rotor.Front.Pair.Compass.Queue.range _ _).1
  apply recoverEntry
  cases a <;> cases b <;> simp only [(rates _).1,(rates _).2] at a1 b1 <;> omega

end Final
end Rule30.Watched.Control.Seven.Edge.Sound.Balance
