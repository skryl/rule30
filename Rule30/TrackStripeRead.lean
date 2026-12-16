import Rule30.TrackStripeDistinct

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

def Marker (x : Row) (i : Int) :=
  x (i-2)=false ∧ x (i-1)=false ∧ x i=true

theorem locate (u : Word) (i : Int) : Marker (input u) i ↔ i=edge u := by
  constructor
  · rintro ⟨g,_,f⟩
    unfold input at g f
    rw [decide_eq_false_iff_not] at g
    rw [decide_eq_true_eq] at f
    have y := even u
    unfold edge at *
    omega
  rintro rfl
  exact ⟨blank u _ (.inl (by omega)),blank u _ (.inl (by omega)),beginAt u⟩

variable {u : Word} {a j : Nat} {b : Bool} {v : Word}

theorem dual (e : a=launch j (b::v)) :
    Trial u (a+2^j) j b ∧ Trial u (a+3*2^j) j (!b) := by
  have := Nat.two_pow_pos j
  constructor <;> apply trial (by omega) <;> apply rank <;> rw [e]
  · cases b
    · exact fall j v
    rw [TrackNeedle.short,indexed];rfl
  cases b
  · rw [long,indexed];rfl
  exact rise j v


theorem selected (h : u≠[]) {p : Wire} (g : Channel u p) (e : a=launch j (b::v))
    (l : j%3=0) :
    let d := depth u (j+1)
    (p (a+2^j)).high=raw u (a+2^j) d ∧
    (p (a+2^j)).high=b ∧ raw u (a+3*2^j) d= !b := by
  have z := Nat.two_pow_pos j
  have q : 0<a+2^j := by omega
  have f := ((receipt h _ _ _ q).mp (g _ q)).2.1
  have t : (p (a+2^j)).high=b := by
    rw [e] at f ⊢
    cases b
    · rw [rank (fall j v)] at f
      exact Bool.eq_false_iff.mpr (fun y => by have := f.mp y;omega)
    rw [TrackNeedle.short,rank (indexed ..)] at f
    rw [TrackNeedle.short]
    exact f.mpr (by omega)
  have y := dual (u:=u) e
  exact ⟨t.trans y.1.literal.symm,t,y.2.literal⟩

theorem terminal (h : u≠[]) {p : Wire} (g : Channel u p) (e : a=launch j v) :
    (p a).fresh=true ↔ v=[] := by
  have w : 0<a := by rw [e];exact (Queue.range ..).1
  rw [((receipt h _ _ _ w).mp (g a w)).2.2,e]
  cases v with
  | nil => exact iff_of_true ⟨j,Queue.vacant _⟩ rfl
  | cons c v =>
    exact iff_of_false (thin (TrackNeedle.full ..).1 (strict ..)) (by simp)

end Rule30.TrackStripe
