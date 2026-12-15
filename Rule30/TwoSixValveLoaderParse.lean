import Rule30.TwoSixValveLoader

/-!
A stationary prefix announces its own end. Even a later prefix
containing unrelated output cannot pass the full-key test again.
The tap scout cannot finish the requested prefix before the last
key bit has been received.
-/
namespace Rule30.Two.Six.Valve.Loader
open Ray (Table)
open Ray.Field (Board)
open Log (Entry)
open Rail (arity key program source)

def sampled (s : Board) (n : Nat) :=
  (List.range n).map fun t => run s.row t (-3)

def check (w : List Bool) (m : Nat) : Bool :=
  let a := source w m
  Log.clean a && decide (key (program w m) a=w)

def complete (w : List Bool) := check w (arity w)

theorem length (s : Board) (n : Nat) : (sampled s n).length=n := by simp [sampled]

theorem whole (w : List Bool) : sampled (seed w) w.length=w := by
  apply List.ext_getElem (length ..)
  intro j _ l
  simp only [sampled,List.getElem_map,List.getElem_range,emitted _ _ l]

theorem longer (s : Board) {i j : Nat} (l : i≤j) : sampled s i<+:sampled s j := by
  apply List.IsPrefix.map
  rw [List.prefix_iff_eq_take,List.length_range]
  apply List.ext_getElem
  · simp only [List.length_take,List.length_range,Nat.min_eq_left l]
  intro k _ _
  rw [List.getElem_take,List.getElem_range,List.getElem_range]

variable {m : Nat} {p : Table m} {a : Entry m}

theorem complete_iff (v : List Bool) :
    complete v=true ↔ ∃ n, ∃ q : Table n, ∃ z : Entry n, Log.valid z ∧ key q z=v := by
  constructor
  · simp only [complete,check,Bool.and_eq_true,Log.clean_iff,decide_eq_true_eq]
    exact fun h => ⟨_,_,_,h.1,h.2⟩
  rintro ⟨n,q,z,g,rfl⟩
  have e : key q z<+:key q z := List.prefix_rfl
  rw [complete,Rail.number e g]
  simp only [check,Rail.recover e g,Rail.original e g,
    (Log.clean_iff _).mpr g,decide_eq_true rfl,Bool.and_self]
  rfl

theorem sharp (h : Log.valid a) (p : Table m) (n : Nat) :
    complete (sampled (seed (key p a)) n)=true ↔ n=(key p a).length := by
  constructor
  · intro d
    obtain ⟨k,q,z,g,e⟩ := (complete_iff _).mp d
    let s := seed (key p a)
    let d := max n (key p a).length
    have x : key p a<+:sampled s d := by
      have t := longer s (Nat.le_max_right n (key p a).length)
      unfold s at t
      rw [whole] at t
      exact t
    have y : key q z<+:sampled s d := by rw [e];exact longer s (Nat.le_max_left ..)
    obtain ⟨r,u,v⟩ := Rail.unique x h y g
    subst k
    have f := eq_of_heq u
    have j := eq_of_heq v
    subst q z
    rw [e,length]
  rintro rfl
  rw [whole]
  exact (complete_iff _).mpr ⟨_,p,a,h,rfl⟩

theorem available {s : Board} {n : Nat} {z : Scout.Line} (f : Scout.Found s n z) :
    n≤z.now := by
  induction f with
  | empty => exact Nat.le_refl 0
  | more _ h ih =>
    obtain ⟨t,j,_,rfl⟩ := h
    simp only [Scout.add]
    omega

end Rule30.Two.Six.Valve.Loader
