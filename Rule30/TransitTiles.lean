import Rule30.TransitFew

/-!
Period-15 columns for right-moving Rule 30. Two length-31 blocks
share the same boundary columns. A length-33 block changes the
padding, and a length-30 block closes the row one phase later.
-/
namespace Rule30.Transit.ShortOrbits

abbrev Edge := Nat × Nat

def col : List Nat → Edge → Nat → Nat
  | [], e, 0 => e.1
  | [], e, _+1 => e.2
  | a::_, _, 0 => a
  | _::v, e, i+1 => col v e i

def tip (v : List Nat) (e : Edge) : Edge := (col v e 0,col v e 1)

def read (a t : Nat) := a.testBit (t%15)

def Valid (v : List Nat) (e : Edge) :=
  ∀ i : Fin v.length, ∀ t : Fin 15,
    read (col v e i.val) (t.val+1) =
      (read (col v e i.val) t.val ^^
        (read (col v e (i.val+1)) t.val || read (col v e (i.val+2)) t.val))

theorem inside (v w : List Nat) (e : Edge) (i : Nat) (lt : i < v.length+2) :
    col (v++w) e i = col v (tip w e) i := by
  induction v generalizing i with
  | nil =>
    simp only [List.length_nil] at lt
    match i with
    | 0 => rfl
    | 1 => rfl
    | _+2 => omega
  | cons a v ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.length_cons] at lt
      exact ih _ (by omega)

theorem outside (v w : List Nat) (e : Edge) (i : Nat) :
    col (v++w) e (v.length+i) = col w e i := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,col]
    exact ih

theorem tip_append (v w : List Nat) (e : Edge) :
    tip (v++w) e = tip v (tip w e) := by
  unfold tip
  rw [inside v w e 0 (by omega),inside v w e 1 (by omega)]
  rfl

theorem Valid.append {v w : List Nat} {e : Edge}
    (a : Valid v (tip w e)) (b : Valid w e) : Valid (v++w) e := by
  rintro ⟨i,lt⟩ t
  simp only
  rw [List.length_append] at lt
  by_cases h : i < v.length
  · rw [inside v w e i (by omega),inside v w e (i+1) (by omega),
      inside v w e (i+2) (by omega)]
    exact a ⟨i,h⟩ t
  · let j := i-v.length
    rw [show i=v.length+j by unfold j;omega,
      Nat.add_assoc v.length j 1,Nat.add_assoc v.length j 2,outside,outside,outside]
    exact b ⟨j,by unfold j;omega⟩ t

def root : Edge := (5461,23930)
def shifted : Edge := (19114,11965)

def block : Bool → List Nat
  | false => [5461,23930,21125,13126,10949,10917,21927,10836,13684,11082,11470,
    12969,10921,27605,5165,6707,22058,21802,11581,21154,11171,23122,26226,
    5451,21834,24238,8553,20889,12629,10581,27050]
  | true => [5461,23930,21125,13126,10949,10917,21927,10836,13684,11082,11470,
    12969,10921,27605,5165,6707,22058,21802,11573,21162,11183,23120,26216,
    21848,21844,31412,17738,18094,9577,26009,5717]

def padding : List Nat :=
  [5461,23930,21125,13126,10949,10917,21926,10837,30069,2890,3277,2731,19114,
    19798,10921,27605,5165,6707,22058,21802,11581,21154,11171,23122,26226,
    5451,21834,24238,8553,20889,12629,10581,27050]

def bridge : List Nat :=
  [5461,23930,21125,13126,10949,10917,21926,27221,5493,8011,20684,20650,26794,
    6359,21672,21684,27340,22186,22954,25941,5482,5781,6495,21968,21808,
    27432,23720,21172,29388,19242]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem checked :
    (∀ b, Valid (block b) root) ∧ Valid padding root ∧ Valid bridge shifted := by
  unfold Valid
  decide +kernel

theorem phases (t : Nat) :
    read shifted.1 t = read root.1 (t+1) ∧ read shifted.2 t = read root.2 (t+1) := by
  have q : ∀ s : Fin 15, read shifted.1 s.val = read root.1 (s.val+1) ∧
      read shifted.2 s.val = read root.2 (s.val+1) := by decide +kernel
  have a := q ⟨t%15,Nat.mod_lt _ (by decide)⟩
  unfold read at *
  simpa only [Nat.mod_mod,Nat.mod_add_mod] using a

end Rule30.Transit.ShortOrbits
