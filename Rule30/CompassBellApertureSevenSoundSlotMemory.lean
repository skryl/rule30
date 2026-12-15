import Rule30.CompassBellApertureSevenSoundSlotLanguage

/-! Companions sharing the same date remain distinguishable
strictly above one common moving ray, at any time. Distinct
positive inputs also have distinct first alarms at fixed size. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

def master (n : Nat) := Bank.master (basis n).ref (dial n) 0
def displacement (n : Nat) := (master n).tap (site n)-origin n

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


private theorem recoverEntry {x y : Bits} (e : entry x=entry y) : x=y := by
  apply (Fast.comparison 0 _ _).mp
  unfold entry at e
  rw [e]

private theorem expLt {i j : Nat} (h : i<j) : 2^i<2^j := by
  have t := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [Nat.pow_succ] at t
  have := Nat.two_pow_pos i
  omega

theorem separate {n p q : Nat} (h : gap n p=gap n q) : p=q := by
  have e := Nat.eq_of_mul_eq_mul_right (show 0<odd n from by have := residue n;omega) h
  rcases Nat.lt_trichotomy p q with g|g|g
  · exact False.elim (Nat.ne_of_lt (expLt (show power n p<power n q by unfold power;omega)) e)
  · exact g
  exact False.elim (Nat.ne_of_lt (expLt (show power n q<power n p by unfold power;omega)) e.symm)

namespace Data
variable (a : Data) (p : Nat) (l : p≤a.m) (b : Bool)
include l

theorem above (t : Nat) (i : Int) (r : origin a.n≤i) :
    let v := a.raw p b
    Ruler.frame (physical v) t i=
      Ruler.frame ((master a.n).row (entry v)) t (i+displacement a.n) := by
  let v := a.raw p b
  have z : (clock v).tap (site (level v))=origin a.n := a.fixed p l b
  have u : level v=a.n := a.readLevel p b l
  rw [tap] at z
  let q := feed v
  have e : q.shift-533*↑(offset v)=displacement a.n := by
    rw [displacement,master,Bank.tap,←z,Shell.Feed.shift]
    change (basis (level v)).ref.tap (site (level v))-(feed v).ray-_=_
    rw [u];omega
  have g := q.trace t (i-533*↑(offset v)) (by unfold q;omega)
  change Ruler.frame (physical v) t i=Ruler.frame ((master a.n).row (entry v)) t (i+displacement a.n)
  rw [physical,Balance.translated,view,g,←e,
    show i-533*↑(offset v)+q.shift=i+(q.shift-533*↑(offset v)) by omega,master,Bank.row]
  rw [←u]
  rfl

theorem small : entry (a.raw p b)<2^site a.n := by
  have h : entry (a.raw p b)≤2^(3*index a.n) := by
    apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range _ _).2
    apply Nat.pow_le_pow_right (by decide)
    rw [Rotor.Front.Pair.Compass.Queue.limit,Nat.zero_add,a.full p b l]
    have y : a.size≤index a.n := long _
    omega
  rw [site,Nat.pow_succ]
  have := Nat.two_pow_pos (3*index a.n)
  omega

theorem timingLaw : first (a.raw p b)+2210*stages (a.raw p b)=Shell.date (epoch a.n) 0 := by
  have e := Frame.timing (a.fits p l b) 0
  rw [Nat.add_zero] at e
  exact e

theorem distinct (q : Nat) (k : q≤a.m) (e : a.raw p false=a.raw q false) : p=q := by
  have u := a.difference p l
  rw [e,a.difference q k,a.constant p l,a.constant q k] at u
  exact separate (Nat.add_left_cancel u.symm)

variable (d : Data) (q : Nat) (k : q≤d.m) (c : Bool)
include k

theorem readback (u : a.n=d.n) {t : Nat}
    (h : ∀i>origin a.n,Ruler.frame (physical (a.raw p b)) t i=
      Ruler.frame (physical (d.raw q c)) t i) : a.raw p b=d.raw q c := by
  apply recoverEntry
  rw [←Nat.mod_eq_of_lt (a.small p l b),←Nat.mod_eq_of_lt (d.small q k c),←u]
  apply matching (t:=t) (master a.n)
  intro i r
  let j := i-displacement a.n
  have m : origin a.n<j := by unfold j displacement;omega
  have y := a.above p l b t j (by omega)
  have z := d.above q k c t j (by rw [←u];omega)
  dsimp only at y z
  rw [←u] at z
  have g := h j m
  rw [y,z,show j+displacement a.n=i by unfold j;omega] at g
  exact g

theorem unique (u : a.n=d.n)
    (h : time (a.raw p b)=time (d.raw q c) ∨ first (a.raw p b)=first (d.raw q c)) :
    a.filled=d.filled := by
  have z : time (a.raw p b)=time (d.raw q c) := by
    rcases h with h|h
    · exact h
    have y := a.fits p l b
    have r := a.timingLaw p l b
    rw [u] at y r
    have a1 := d.fits q k c
    have b1 := d.timingLaw q k c
    omega
  rw [time,time,a.readLevel p b l,d.readLevel q c k,u] at z
  have g := Nat.eq_of_mul_eq_mul_left (positive _) z
  have v := a.stamp p l b
  rw [u,g] at v
  exact recoverEntry (Nat.add_right_cancel (v.trans (d.stamp q k c).symm))

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
