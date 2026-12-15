import Rule30.CompassQueueFlareLateRoute

/-! On an arbitrary row, two complete Queue parses must agree.
This applies to a row produced by a diagnostic intervention even
if the row lies off the calibrated clock's ordinary orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open Fast (Clock precision)
open Ruler (frame)

variable {c : Clock} {j k n : Nat} {w v : Word} {x y : Row}

theorem contained (c : Clock) (e : j≤k) : c.tap k≤c.tap j := by
  rcases Nat.eq_or_lt_of_le e with z|z
  · rw [z];omega
  exact Int.le_of_lt (c.decreasing z)

theorem transfer (l : precision j w≤k) (e : ∀ i>c.tap k,x i=y i)
    (h : c.parse y j w=true) : c.parse x j w=true := by
  rw [Clock.parse,Clock.check,c.band] at h ⊢
  intro i p q
  exact (e i (Int.lt_of_le_of_lt (contained c l) p)).trans (h i p q)

private theorem compare (h : c.parse x j w=true) (g : c.parse x k v=true)
    (l : precision j w≤precision k v) : j=k ∧ w=v := by
  let m := c.offset (launch k v) (precision k v)
  have p : c.parse (c.row m) j w=true := by
    rw [Clock.parse,Clock.check,c.band] at h g ⊢
    intro i a b
    exact (g i (Int.lt_of_le_of_lt (contained c l) a) b).symm.trans (h i a b)
  rw [Clock.parse,c.test,show m=c.offset (launch k v) (precision k v) from rfl,
    c.offset_age] at p
  obtain ⟨d,a⟩ := Nat.pow_dvd_pow 2 l
  rw [a,Nat.mul_assoc,Nat.add_mul_mod_self_left] at p
  have b := Fast.position p
  subst k
  exact ⟨rfl,((Fast.comparison ..).mp p).symm⟩

theorem unique (h : c.parse x j w=true) (g : c.parse x k v=true) : j=k ∧ w=v := by
  rcases Nat.le_total (precision j w) (precision k v) with l|l
  · exact compare h g l
  have a := compare g h l
  exact ⟨a.1.symm,a.2.symm⟩

theorem emptyStops (h : c.parse x j []=true) (s : List Nat) (t : Nat) :
    ¬c.RawMove s x t := by
  rintro ⟨k,b,u,g,_⟩
  exact List.cons_ne_nil _ _ (unique g h).2

theorem rawZero (h : c.parse x 3 [false]=true) (s : List Nat) (t : Nat) :
    c.RawMove s x t ↔ t=24 := by
  constructor
  · rintro ⟨k,b,u,g,e⟩
    obtain ⟨rfl,f⟩ := unique g h
    obtain ⟨rfl,rfl⟩ := List.cons.inj f
    exact e
  rintro rfl
  exact ⟨3,false,[],h,rfl⟩

theorem propagated (e : ∀ i>c.tap k,x i=c.row n i) (t : Nat) :
    ∀ i>c.tap k,frame x (c.P*t) i=c.row (n+t) i := by
  intro i hi
  rw [c.add]
  exact Ruler.same (a:=i) (fun z h => e _ (Int.lt_of_lt_of_le hi h)) _ _ (Int.le_refl _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
