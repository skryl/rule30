import Rule30.CompassBellApertureSevenSoundPowerTip

/-! Read the literal initial tape from one common zero-age
master and an observed right endpoint. The input remains
distinguishable at every common physical time. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

theorem original (w v : Bits) (r : Int) (e : Last (code.row w) r)
    (l : v.length≤length w.length) :
    (master w.length).parse (raised (code.row w) r) 0 v=true ↔ raw w=v := by
  have h := rightmost w 0
  rw [Ruler.origin] at h
  rw [e.unique h]
  let c := master w.length
  have a := c.test (entry w) (Rotor.Front.Pair.Compass.Queue.launch 0 v) (Fast.precision 0 v)
  rw [show c.E=0 from rfl,Nat.zero_add] at a
  rw [←Fast.comparison 0,←show entry w=Rotor.Front.Pair.Compass.Queue.launch 0 (raw w) from rfl,
    ←a,Fast.Clock.parse,Fast.Clock.check,Fast.Clock.check,Fast.Clock.band,Fast.Clock.band]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro b
  have j : Fast.precision 0 v<site w.length (bracket w) := by
    unfold Fast.precision site index commands
    omega
  have z := c.decreasing j
  have u : origin w.length≤i-displacement w := by
    unfold displacement
    change c.tap _<i at b
    unfold c at *
    omega
  have t := above w 0 _ u
  rw [Ruler.origin,Ruler.origin,Int.sub_add_cancel] at t
  rw [raised,tip,show radius-1-(radius-1-displacement w)=displacement w by omega,t]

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

theorem readback {w v : Bits} (l : w.length=v.length) {t : Nat}
    (h : ∀i>origin w.length,Ruler.frame (code.row w) t i=Ruler.frame (code.row v) t i) :
    w=v := by
  have a := nearTip w
  have b := nearTip v
  rw [←l] at b
  have y := rightmost w t
  have z := rightmost v t
  have u : tip w=tip v := by
    rcases Int.lt_trichotomy (tip w) (tip v) with g|g|g
    · exact False.elim (Bool.false_ne_true ((y.2 _ g).symm.trans ((h _ b).trans z.1)))
    · exact g
    exact False.elim (Bool.false_ne_true ((z.2 _ g).symm.trans ((h _ a).symm.trans y.1)))
  have eq : displacement w=displacement v := by unfold tip at u;omega
  apply rankEqual
  rw [←Nat.mod_eq_of_lt (short w),←Nat.mod_eq_of_lt (short v),←l]
  apply matching (master w.length) (t:=t)
  intro i hi
  have k : 3*length w.length+1<site w.length (bracket w) := by
    unfold site index commands;omega
  have g := (master w.length).decreasing k
  let r := i-displacement w
  have m : origin w.length<r := by unfold r displacement;omega
  have q := h r m
  rw [above _ _ _ (by omega),above v t _ (by rw [←l];omega),←eq,←l,
    show r+displacement w=i by unfold r;omega] at q
  exact q

end Rule30.Watched.Control.Seven.Edge.Sound.Population
