import Rule30.TrackChimeFrostFlightGaugeRead

/-! Take the marks of the most recent station at arming time.
On a nonempty command their joint period is exactly half the
required appending interval, irrespective of previous writes. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Recent (x : Row) (e : Int) (s : Nat) (p : List Nat) :=
  ∃j t d q,p=d::q ∧ Epoch x e j t d q ∧ t≤s ∧
    ∀k r a b,Epoch x e k r a b → r≤s → r≤t

theorem grows (j k : Nat) (h : j≤k) : unitAt j≤unitAt k :=
  Nat.pow_le_pow_right (show 0<2 by decide) (show 3*j≤3*k by omega)

variable {w u : Word} {i n : Nat} {b : Bool}

theorem horizon (g : Online.At w i (b::u) n) :
    2*unitAt (i+u.length)<Arm w i n ∧
      Arm w i n+Stencil.lead i<2*unitAt (i+u.length+1) := by
  have f (k : Nat) : unitAt (i+k)=unitAt k*unitAt i := by
    rw [unitAt,unitAt,unitAt,Nat.mul_add,Nat.pow_add,Nat.mul_comm]
  have p : 0<unitAt i := Nat.two_pow_pos _
  have d := Nat.mul_lt_mul_of_pos_right
    ((Ribbon.epoch (b::u) u.length).mpr (by simp)) p
  have h := Nat.mul_le_mul_right (unitAt i)
    (Stencil.loaded (b::u) (u.length+1) (by simp))
  rw [Nat.mul_assoc,←f] at d
  rw [←f,←Nat.add_assoc,stretched] at h
  have v : age w+n=age (b::u)*unitAt i := g
  have z := (Stencil.limits i).2.2
  have a := grows i (i+u.length) (by omega)
  rw [Arm,stretched];omega

theorem recent (g : Online.At w i (b::u) n) (p : List Nat) :
    Recent (Ribbon.row w) (Ribbon.edge w) (Arm w i n) p ↔ p=taps (3*(i+u.length)+1+1) := by
  let j := i+u.length
  have f : Epoch (Ribbon.row w) (Ribbon.edge w) j (2*unitAt j) (Ribbon.depth j) (taps (3*j+1)) :=
    (schedule ..).mpr ⟨rfl,rfl,rfl⟩
  have a : 2*unitAt j≤Arm w i n := Nat.le_of_lt (horizon g).1
  have y : Arm w i n<2*unitAt (j+1) := by have z := (horizon g).2;unfold j;omega
  have limit (k : Nat) (l : 2*unitAt k≤Arm w i n) : k≤j := by
    by_cases v : j+1≤k
    · have := grows _ _ v;omega
    omega
  constructor
  · rintro ⟨k,t,d,q,rfl,v,l,m⟩
    obtain ⟨rfl,rfl,rfl⟩ := (schedule ..).mp v
    have z := m _ _ _ _ f a
    have k1 := limit k l
    by_cases e : k+1≤j
    · have x := grows _ _ e
      rw [stretched] at x
      have v : 0<unitAt k := Nat.two_pow_pos _
      omega
    rw [show k=j by omega]
    rfl
  rintro rfl
  refine ⟨_,_,_,_,rfl,f,a,?_⟩
  intro k r a b u l
  obtain ⟨rfl,_,_⟩ := (schedule ..).mp u
  have := grows _ _ (limit k l)
  omega

theorem spacing (i : Nat) (b : Bool) (u : Word) :
    Online.period i (b::u)=2*2^(3*(i+u.length)+1+1) := by
  rw [←Point.range,List.length_cons,←Nat.add_assoc,stretched,unitAt,Nat.pow_succ,Nat.pow_succ]
  omega

end Rule30.TrackChime.Frost.Flight.Gauge
