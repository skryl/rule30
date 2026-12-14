import Rule30.Crossing.EchoField

/-!
For any nonempty word repeat all its instructions on a single orbit.
If each instruction routes the two possible NAND outputs to states
whose NAND values differ, then one edit changes every subsequent NAND.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def start (s : Pair) (ps : List Table) : Row := fun i =>
  if i<0 then field ps i else (code s.1 s.2).testBit i.toNat

def copies (ps : List Table) : Nat → List Table
  | 0 => []
  | k+1 => ps ++ copies ps k

def Distinct (p : Table) := value p.1 ≠ value p.2
def Injective (ps : List Table) := ∀ p ∈ ps, Distinct p

variable {x y : Row} {s t : Pair} {p : Table} {ps : List Table}

theorem right (s : Pair) (ps : List Table) (i : Int) (hi : 13<i) :
    start s ps i = false := by
  rw [start,if_neg (by omega)]
  obtain ⟨c,b⟩ := s
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show code c b < 2^14 by cases c <;> cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem tails (pos : 0 < ps.length) :
    ∃ a d : Nat, 0 < d ∧ ∀ s : Pair,
      (∀ i : Int, i ≤ -(a:Int) → start s ps (i-d) = start s ps i ∧ start s ps i = field ps i) ∧
      (∀ i : Int, 13<i → start s ps i=false) := by
  obtain ⟨a,d,lo,h,_,e⟩ := periodic pos
  refine ⟨a,d,h,fun s => ⟨?_,right s ps⟩⟩
  intro i hi
  rw [start,start,if_pos (by omega),if_pos (by omega)]
  exact ⟨e i hi,rfl⟩

theorem program_append (ps qs : List Table) (y : Row) :
    program (ps++qs) y = program ps (program qs y) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append,program,program,ih]

theorem congruent (ps : List Table) (h : Same x y 0) :
    Same (program ps x) (program ps y) 0 := by
  intro i hi
  have e : Op.Pins x (-i).toNat y := fun j _ hj => h j hj
  exact pin_program ps e _ (by omega) hi

theorem unroll (pos : 0 < ps.length) (n : Nat) :
    Same (field ps) (program (copies ps n) (field ps)) 0 := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [copies,program_append]
    exact fun i hi => (fixed_point pos _ hi).trans (congruent ps ih i hi)

theorem active (s : Pair) (pos : 0 < ps.length) (n : Nat) :
    Acting (start s ps) s (copies ps n) (field ps) := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [start,if_pos hi];exact unroll pos n i hi
  intro i _
  rw [start,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem Acting.reach (as : List Table) (h : Acting x s (as ++ ps) y) :
    Acting (stage x as.length) (execute s as) ps y := by
  rw [Acting,program_append] at h
  exact Acting.through (show Acting x s as (program ps y) from h)

theorem length (ps : List Table) (n : Nat) : (copies ps n).length=ps.length*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem each (s : Pair) (ps : List Table) (pos : 0 < ps.length) (n : Nat) :
    Acting (stage (start s ps) (ps.length*n)) (execute s (copies ps n)) ps (field ps) := by
  have q := (active s pos n).through
  rw [length] at q
  exact ⟨fun i hi => (q.1 i hi).trans (fixed_point pos i hi),q.2⟩

theorem Injective.copies (h : Injective ps) (n : Nat) : Injective (Path.copies ps n) := by
  induction n with
  | zero => intro i hi;simp [Path.copies] at hi
  | succ n ih =>
    intro i hi
    rw [Path.copies,List.mem_append] at hi
    exact hi.elim (h i) (ih i)

theorem Distinct.next (h : Distinct p) (ne : value s ≠ value t) :
    value (step s p) ≠ value (step t p) := by
  rw [step,step,choose,choose]
  cases a : value s <;> cases b : value t
  · exact (ne (a.trans b.symm)).elim
  · exact h
  · exact Ne.symm h
  exact (ne (a.trans b.symm)).elim

theorem Injective.different (h : Injective ps) (ne : value s ≠ value t) :
    value (execute s ps) ≠ value (execute t ps) := by
  induction ps generalizing s t with
  | nil => exact ne
  | cons p ps ih =>
    rw [execute,execute]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      ((h p (by simp)).next ne)

theorem selected_same (x : Row) (s : Pair) (p : Table) :
    select x s p (value s) = advance x := by
  rw [select,show (value s ^^ value s)=false by simp,ordinary]

/-- The two continuations begin from identical rows apart from the
single NAND site at tick five. One is the ordinary continuation.
Any number of further distinguishing instructions preserves the
difference at the physical NAND output. -/
theorem sustained (as : List Table) (h : Acting x s (p::(as++ps)) y)
    (d : Distinct p) (ok : Injective as) :
    let u := stage (select x s p false) as.length
    let v := stage (select x s p true) as.length
    Same u v 0 ∧ second u 0 ≠ second v 0 := by
  have a := Acting.reach as (h.select false)
  have b := Acting.reach as (h.select true)
  refine ⟨fun i hi => (a.1 i hi).trans (b.1 i hi).symm,?_⟩
  rw [a.2.late.1,b.2.late.1]
  exact ok.different d

theorem all_later (s : Pair) (pos : 0 < ps.length) (ok : Injective ps) (n : Nat)
    (before after rest : List Table) (p : Table)
    (eq : copies ps n = before ++ p::(after++rest)) :
    let x := stage (start s ps) before.length
    let t := execute s before
    let u := stage (select x t p false) after.length
    let v := stage (select x t p true) after.length
    (∀ j : Int, j≠0 → edit x (value t ^^ false) false j = edit x (value t ^^ true) false j) ∧
    edit x (value t ^^ false) false 0 = false ∧ edit x (value t ^^ true) false 0 = true ∧
    Same u v 0 ∧ second u 0 ≠ second v 0 := by
  have a := active s pos n
  have d := ok.copies n
  rw [eq] at a d
  have b := Acting.reach before a
  exact ⟨fun j hi => (same_late _ _ false j hi).trans (same_late _ _ true j hi).symm,
    set_late b.2 _,set_late b.2 _,sustained after b
      (d p (by simp)) (fun t ht => d t (by simp [ht]))⟩

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
