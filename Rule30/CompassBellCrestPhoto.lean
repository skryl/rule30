import Rule30.CompassBellCrestInstall

/-!
A snapshot has one fixed header phase and six raw carry cells per
address. A comparison with the snapshot detects the first positive
return, even at a phase other than the blank guard. Thirteen fixed
choices per address recognize the next head clearance.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Ruler (frame)
open Port (master offset carry)
open Port.Signal (size)

abbrev Photo := Nat × Word

def photo (d : Word) (a : Nat) (x : Row) : Photo :=
  (offset x,List.ofFn fun i : Fin (6*a) => x (Port.tap d i.val))

variable (d : Word) (a : Nat)

theorem offset_local {x y : Row} (e : ∀ i : Int, -12≤i → i≤830 → x i=y i) :
    offset x=offset y := by
  have h (k : Nat) (l : k≤415) :
      Odometer.first (fun i => Port.guard (frame x i)) k=
      Odometer.first (fun i => Port.guard (frame y i)) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Odometer.first,Odometer.first,ih (by omega)]
      let r := Odometer.first (fun i => Port.guard (frame y i)) k
      have b : r≤k := (Odometer.first_spec ..).1
      have g (j : Int) (lo : -12≤j) (hi : j≤0) :
          frame x r j=frame y r j := light_cone fun i u v => e i (by omega) (by omega)
      have f : Port.guard (frame x r)=Port.guard (frame y r) := by
        rw [Port.guard,Port.guard,g _ (by decide) (by decide)]
        apply congrArg _
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact forall_congr' fun i => by rw [g _ (by omega) (by omega)]
      rw [f]
  rw [offset,offset,Port.wait,Port.wait,h _ (by decide)]

theorem photo_local {x y : Row}
    (e : ∀ i : Int, Port.tap d (6*a)<i → i≤830 → x i=y i) :
    photo d a x=photo d a y := by
  rw [photo,photo,offset_local (y:=y)
    (fun i l u => e i (Int.lt_of_lt_of_le (Port.under d _) l) u)]
  congr 2
  funext i
  exact e _ ((carry d).earlier i.isLt) (by have := Port.under d i.val; omega)

private theorem now_eq {x y : Row} (e : photo d a x=photo d a y) :
    Port.now d x (6*a)=Port.now d y (6*a) := by
  rw [photo,photo,Prod.mk.injEq] at e
  have v (k : Nat) (l : k<6*a) : x (Port.tap d k)=y (Port.tap d k) := by
    have f := congrArg (fun z : Word => z[k]?) e.2
    simpa [l] using f
  have h (k : Nat) (l : k≤6*a) : Port.passes d x k=Port.passes d y k := by
    induction k with
    | zero => rw [Port.passes,Port.passes,Transit.Front.find,Transit.Front.find]
    | succ k ih =>
      have t := ih (by omega)
      rw [Port.passes,Port.passes] at t
      rw [Port.passes,Port.passes,Transit.Front.find,Transit.Front.find,t,e.1,
        v k (by omega)]
  rw [Port.now,Port.now,e.1,h _ (Nat.le_refl _)]

theorem photo_eq (u v : Nat) :
    photo d a (frame (master d) u)=photo d a (frame (master d) v) ↔
    u%due a=v%due a := by
  constructor
  · intro e
    have f := now_eq d a e
    rwa [Port.now_value,Port.now_value,Port.Signal.period] at f
  intro e
  apply photo_local
  intro i l _
  have h (n : Nat) : frame (master d) n i=frame (master d) (n%due a) i := by
    have f := (carry d).right (6*a) (n%due a) (n/due a) l
    rw [Port.Signal.period,←due,Nat.mod_add_div] at f
    exact f
  rw [h u,h v,e]

def clear (d : Word) (a : Nat) (x : Row) : Bool :=
  !(decide (∀ i : Fin 13, photo d a x≠photo d a (frame (master d) (size a*i.val))))

theorem clear_iff (t : Nat) :
    clear d a (frame (master d) t)=true ↔ size a ∣ t := by
  simp only [clear,Bool.not_eq_true',decide_eq_false_iff_not,ne_eq,photo_eq,due,Nat.mul_comm 13]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro q
    apply h
    intro i e
    apply q
    rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left i.isLt (Port.Signal.positive _))] at e
    exact ⟨i.val+13*(t/(size a*13)),by rw [Nat.mul_add,←e,←Nat.mul_assoc,Nat.mod_add_div]⟩
  rintro ⟨k,rfl⟩
  intro f
  exact f ⟨k%13,by omega⟩ (by rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod])

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
