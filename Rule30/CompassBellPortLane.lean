import Rule30.TransitStrideTriple

/-!
A bit under an even physical return fits into the next three rays.
If a ray flips, write zero there and use twice the current period.
If it stays fixed, use that ray for the bit. An arbitrary-time reader
can follow the very same branch by comparing two real observations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port
open Ruler (frame)
open Transit.Stride (Repeat)

structure Lane where
  a : Int
  p : Nat
  x : Row

namespace Lane

def Ready (c : Lane) :=
  Repeat c.x c.p c.a ∧ c.p%2=0 ∧ ∀ i<c.a, c.x i=false

def grows (c : Lane) := frame c.x c.p (c.a-1) ^^ c.x (c.a-1)

def drop (c : Lane) : Lane := ⟨c.a-1,c.p+c.p,c.x⟩

def slot (c : Lane) : Lane :=
  if c.grows then if c.drop.grows then c.drop.drop else c.drop else c

def store (c : Lane) (b : Bool) : Lane :=
  ⟨c.a-1,c.p,fun i => if i=c.a-1 then b else c.x i⟩

def put (c : Lane) (b : Bool) := c.slot.store b

def write (c : Lane) : List Bool → Lane
  | [] => c
  | b::w => write (c.put b) w

variable {c : Lane}

theorem Ready.drop (h : c.Ready) : c.drop.Ready :=
  ⟨h.1.twice,by simp [Lane.drop,Nat.add_mod,h.2.1],fun i hi => h.2.2 i (by
    unfold Lane.drop at hi; dsimp only at hi; omega)⟩

theorem Ready.slot (h : c.Ready) : c.slot.Ready ∧ c.slot.grows=false := by
  rw [Lane.slot]
  split
  · split
    · refine ⟨h.drop.drop,?_⟩
      have f := h.1.three h.2.1 (c.a-3) (Int.le_refl _)
      simp only [grows,Lane.drop,show c.p+c.p+(c.p+c.p)=4*c.p by omega,
        show c.a-1-1-1=c.a-3 by omega,f,Bool.xor_self]
    exact ⟨h.drop,Bool.eq_false_iff.mpr ‹_›⟩
  exact ⟨h,Bool.eq_false_iff.mpr ‹_›⟩

theorem slot_row (c : Lane) : c.slot.x=c.x := by
  unfold slot
  split
  · split <;> rfl
  rfl

theorem slot_range (c : Lane) : c.a-2≤c.slot.a ∧ c.slot.a≤c.a := by
  unfold slot
  split
  · split <;> dsimp only [drop] <;> omega
  omega

theorem slot_period (c : Lane) : c.slot.p ∣ 4*c.p := by
  unfold slot
  split
  · split
    · exact ⟨1,by dsimp only [drop]; omega⟩
    exact ⟨2,by dsimp only [drop]; omega⟩
  exact Nat.dvd_mul_left _ _

theorem grows_eq {x y : Row} {a : Int} (pre : ∀ i≥a, x i=y i) (p : Nat) :
    (frame x p (a-1) ^^ x (a-1))=(frame y p (a-1) ^^ y (a-1)) := by
  by_cases h : x (a-1)=y (a-1)
  · rw [Ruler.same (a:=a-1) (x:=x) (y:=y) (by
      intro i h'
      by_cases e : i=a-1
      · rw [e,h]
      exact pre i (by omega)) _ _ (by omega),h]
  have u := (Ruler.front (j:=a-1) ⟨h,fun i hi => pre i (by omega)⟩ p).1
  exact (show ∀ a b c d : Bool, a≠b → c≠d → (c ^^ a)=(d ^^ b) by decide) _ _ _ _ h u

theorem repeat_under {x y : Row} {a : Int} {p : Nat} (r : Repeat x p a)
    (pre : ∀ i≥a, x i=y i) : Repeat y p a := by
  intro i h
  rw [←Ruler.same pre p i h, r i h,pre i h]

theorem stay {x y : Row} {a : Int} {p : Nat} (r : Repeat x p a)
    (pre : ∀ i≥a, x i=y i) (g : (frame x p (a-1) ^^ x (a-1))=false) :
    Repeat y p (a-1) := by
  intro i h
  by_cases e : i=a-1
  · rw [e]
    rw [grows_eq pre] at g
    exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ g
  exact repeat_under r pre i (by omega)

theorem Ready.put (h : c.Ready) (b : Bool) : (c.put b).Ready := by
  obtain ⟨u,g⟩ := h.slot
  refine ⟨stay u.1 (fun i hi => ?_) g,u.2.1,?_⟩
  · simp only [Lane.put,store,if_neg (show i≠c.slot.a-1 by omega)]
  intro i hi
  dsimp only [Lane.put,store] at hi ⊢
  rw [if_neg (by omega),u.2.2 _ (by omega)]

end Lane
end Rule30.Rotor.Front.Pair.Compass.Bell.Port
