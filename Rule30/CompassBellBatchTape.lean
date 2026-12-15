import Rule30.CompassBellBatchRounds
import Rule30.CompassBellApertureGeneration

/-!
Literal raw tapes. The first generation reads six cells at a time.
It filters both fields of each record independently and generates
the first queue of counts. Every original command is unmarked.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch

abbrev Inputs := List (Bits × Bits)

def weight : Bits → Nat
  | [] => 0
  | b::w => b.toNat + weight w

def field : Bits → Bits
  | [] => []
  | b::w => issue b ++ field w

def split := data false ++ gap
def close := data false ++ stop

def packet : Inputs → Bits
  | [] => []
  | (u,v)::xs => (field u ++ split) ++ (field v ++ close) ++ packet xs

def counts (xs : Inputs) : Counts := xs.map fun (u,v) => (weight u,weight v)

theorem field_size (u : Bits) : (field u).length=6*u.length := by
  induction u with
  | nil => rfl
  | cons b w ih =>
    rw [field,List.length_append,ih,List.length_cons,show (issue b).length=6 from rfl]
    omega

theorem field_bound (u : Bits) : weight u ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons b u ih =>
    cases b <;> simp only [weight,Bool.toNat_false,Bool.toNat_true,List.length_cons] <;> omega

theorem packet_size (u v : Bits) (xs : Inputs) :
    (packet ((u,v)::xs)).length=6*(u.length+v.length+2)+(packet xs).length := by
  simp only [packet,List.length_append,field_size,
    show split.length=6 from rfl,show close.length=6 from rfl]
  omega

theorem read_field (u : Bits) : Reads 0 (field u) 0 (units (weight u)) := by
  induction u with
  | nil => exact empty _
  | cons b u ih =>
    have g := ((first false).join (other b)).join ih
    cases b
    · simpa only [field,weight,Bool.toNat_false,Nat.zero_add,List.nil_append,
        Bool.false_eq_true,if_false,issue] using g
    rw [weight,Bool.toNat_true,Nat.add_comm]
    exact g

theorem generate (xs : Inputs) : Reads 0 (packet xs) 0 (queues (counts xs)) := by
  induction xs with
  | nil => exact empty _
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    have r := (read_field u).join ((first false).join sepRight)
    have s := (read_field v).join ((first false).join finish)
    have g := (r.join s).join ih
    rw [List.nil_append,List.nil_append,←List.append_assoc (units (weight u)++gap)] at g
    exact g

theorem unmarked (xs : Inputs) (i : Nat) (b : i<(packet xs).length) :
    ¬Mark (At (start (packet xs)) i) := (generate xs).whole.quiet b

def width : Inputs → Nat
  | [] => 0
  | (u,v)::xs => max (max u.length v.length) (width xs)

def depth (xs : Inputs) := (width xs).log2+1

theorem count_bound (xs : Inputs) (p : Nat × Nat) (m : p∈counts xs) :
    p.1≤width xs ∧ p.2≤width xs := by
  induction xs with
  | nil => simp [counts] at m
  | cons y xs ih =>
    obtain ⟨u,v⟩ := y
    change p∈(weight u,weight v)::counts xs at m
    rw [width]
    rcases List.mem_cons.mp m with rfl|t
    · exact ⟨Nat.le_trans (field_bound u) (by omega),Nat.le_trans (field_bound v) (by omega)⟩
    obtain ⟨a,b⟩ := ih t
    omega

theorem enough (xs : Inputs) : Small (depth xs) (counts xs) := by
  intro p m
  obtain ⟨a,b⟩ := count_bound xs p m
  exact ⟨Nat.lt_of_le_of_lt a Nat.lt_log2_self,Nat.lt_of_le_of_lt b Nat.lt_log2_self⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch
