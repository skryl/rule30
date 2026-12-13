import Rule30.Front
import Rule30.Simulation

/-! Compile a finite input stream, without computing any tag transitions. -/
namespace Rule30.Reader

def flip (x : Row) (n : Nat) : Row := fun i =>
  if i = -(n : Int) then !(x i) else x i

theorem flip_front (x : Row) (n : Nat) : Rightmost (flip x n) x (-(n : Int)) := by
  constructor
  · simp [flip]
  · intro i hi
    simp [flip, show i ≠ -(n : Int) by omega]

def tune (x : Row) (n : Nat) (b : Bool) : Row :=
  if run x n 0 = b then x else flip x n

theorem tuned (x : Row) (n : Nat) (b : Bool) : run (tune x n b) n 0 = b := by
  unfold tune
  split
  · assumption
  · rename_i h
    have hn := ((flip_front x n).after n).1
    rw [show -(n : Int) + n = 0 by omega] at hn
    cases b <;> cases he : run x n 0 <;> cases hf : run (flip x n) n 0 <;> simp_all

theorem unchanged (x : Row) (n : Nat) (b : Bool) {i : Nat} (hi : i < n) :
    run (tune x n b) i 0 = run x i 0 := by
  unfold tune
  split
  · rfl
  · exact ((flip_front x n).after i).2 0 (by omega)

/-- Input is in reverse order for structural recursion. -/
def build : List Bool → Row
  | [] => fun _ => false
  | b :: bs => tune (build bs) bs.length b

def Reads (x : Row) (bits : List Bool) : Prop :=
  ∀ i b, bits[i]? = some b → run x i 0 = b

theorem build_reads (bs : List Bool) : Reads (build bs) bs.reverse := by
  induction bs with
  | nil => simp [Reads]
  | cons b bs ih =>
    intro i a h
    rw [List.reverse_cons] at h
    by_cases hi : i < bs.reverse.length
    · rw [List.getElem?_append_left hi] at h
      rw [build, unchanged _ _ _ (by simpa using hi)]
      exact ih i a h
    · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at h
      split at h
      · rename_i hz
        have eq : i = bs.length := by rw [List.length_reverse] at hi hz; omega
        cases h
        rw [eq, build, tuned]
      · contradiction

theorem support (bs : List Bool) (i : Int) (h : i ≤ -(bs.length : Int) ∨ 0 < i) :
    build bs i = false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, Int.natCast_succ] at h
    have he := ih (by omega)
    rw [build, tune]
    split <;> simp [flip, he, show i ≠ -(bs.length : Int) by omega]

def blank : Period := ⟨[false], by decide⟩

theorem blank_read (n : Nat) : blank.read n = false := by
  simp [Period.read, blank]

/-- A temporal code 0 ↦ 00, 1 ↦ 10, terminated by 11. -/
def packet : List Bool → List Bool
  | [] => [true, true]
  | b :: bs => b :: false :: packet bs

def input (w : List Bool) := (packet w).reverse

def encoding : Encoding where
  left := blank
  right := blank
  start w := 1 - ((input w).length : Int)
  data w := List.ofFn fun j : Fin (input w).length =>
    build (input w) (1 - ((input w).length : Int) + j.val)

theorem row_eq (w : List Bool) : encoding.row w = build (input w) := by
  funext i
  simp only [Encoding.row, encoding, blank_read, List.length_ofFn]
  split
  · exact (support _ i (by omega)).symm
  · dsimp only
    split
    · rw [List.get_eq_getElem, List.getElem_ofFn]
      dsimp only
      congr 1
      omega
    · exact (support _ i (by omega)).symm

theorem read_packet (w : List Bool) : Reads (encoding.row w) (packet w) := by
  rw [row_eq]
  simpa only [input, List.reverse_reverse] using build_reads (input w)

-- Two successive 1s at cell 0 are equivalent to 01 at sites -1 and 0.
def stop : Detector := ⟨-1, [false, true], by decide⟩

theorem fires_iff (x : Row) : stop.fires x ↔ x 0 = true ∧ step x 0 = true := by
  have pair : stop.fires x ↔ x (-1) = false ∧ x 0 = true := by
    constructor
    · intro h
      exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩
    · rintro ⟨a, b⟩ ⟨i, hi⟩
      change i < 2 at hi
      match i with
      | 0 => exact a
      | 1 => exact b
      | _ + 2 => omega
  rw [pair]
  simp only [step, localRule, show (0 : Int) - 1 = -1 by decide]
  cases x (-1) <;> cases x 0 <;> simp

def delete : CTS.Program := ⟨1, by decide, fun _ => []⟩

def reader : Simulation (@CTS.next delete) (@CTS.halted delete) stop where
  Rel c x := Reads x (packet c.tape)
  finish := by
    intro c x h hd
    rw [show c.tape = [] from hd] at h
    exact ⟨0, (fires_iff x).2 ⟨h 0 true rfl, h 1 true rfl⟩⟩
  advance := by
    intro c x h hn
    cases hw : c.tape with
    | nil => exact False.elim (hn hw)
    | cons b bs =>
      rw [hw, packet] at h
      have sep : step x 0 = false := h 1 false rfl
      have eq : (CTS.next c).tape = bs := by simp [CTS.next, hw, delete]
      refine ⟨2, by decide, ?_, ?_⟩
      · rw [eq]
        intro i a ha
        rw [← run_add, Nat.add_comm]
        exact h (i+2) a ha
      · intro j hj hf
        have hh := (fires_iff _).1 hf
        match j with
        | 0 => exact Bool.noConfusion (sep.symm.trans hh.2)
        | 1 => exact Bool.noConfusion (sep.symm.trans hh.1)
        | _ + 2 => omega

def certificate : CTS.Certificate delete where
  encoding := encoding
  detector := stop
  sim := reader
  init := read_packet

theorem correct (w : List Bool) :
    Halts CTS.next CTS.halted (CTS.initial delete w) ↔ stop.eventually (encoding.row w) :=
  certificate.correct w

end Rule30.Reader
