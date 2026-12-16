import Rule30.DoubleRelayBobbinTrackDelay

/-! In an ordinary cyclic tag system, arbitrarily large tape sizes
exclude every repeated configuration. There are finitely many short
tapes at finitely many phases, so eventually every tape is long.
The track compiler guarantees this alternative on every infinite
controller computation. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
variable {p : CTS.Program} (x : CTS.Config p)

def Unbounded := ∀b,Peak x b

def Distinct := ∀i j : Nat,i<j →
  iterateSource CTS.next x i≠iterateSource CTS.next x j

def Escapes := ∀b : Nat,∃t,∀n≥t,b<(iterateSource CTS.next x n).tape.length

private theorem bounded_before (j : Nat) :
    ∃b,∀i<j,(iterateSource CTS.next x i).tape.length≤b := by
  induction j with
  | zero => exact ⟨0,by intros;omega⟩
  | succ j ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (iterateSource CTS.next x j).tape.length,?_⟩
    intro i d
    by_cases e : i=j
    · subst i;exact Nat.le_max_right _ _
    exact Nat.le_trans (h i (by omega)) (Nat.le_max_left _ _)

variable {x : CTS.Config p}

theorem bounded_of_repeat {i j : Nat} (lt : i<j)
    (e : iterateSource CTS.next x i=iterateSource CTS.next x j) :
    ∃b,∀k,(iterateSource CTS.next x k).tape.length≤b := by
  obtain ⟨b,h⟩ := bounded_before x j
  refine ⟨b,fun k => ?_⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases v : k<j
    · exact h k v
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt v)
    rw [Code.plus,←e,←Code.plus]
    exact ih _ (by omega)

theorem Unbounded.distinct (h : Unbounded x) : Distinct x := by
  intro i j lt e
  obtain ⟨b,g⟩ := bounded_of_repeat lt e
  obtain ⟨k,d⟩ := h (b+1)
  exact Nat.not_succ_le_self _ (Nat.le_trans d (g k))

private def words : Nat → List Word
  | 0 => [[]]
  | b+1 => [] :: (words b).flatMap (fun u => [false::u,true::u])

private theorem mem_words {u : Word} {b : Nat} (l : u.length≤b) : u∈words b := by
  induction b generalizing u with
  | zero =>
    have e : u=[] := List.length_eq_zero_iff.mp (by omega)
    rw [e];exact .head _
  | succ b ih =>
    cases u with
    | nil => exact .head _
    | cons a u =>
      rw [List.length_cons] at l
      exact .tail _ (List.mem_flatMap.mpr ⟨u,ih (by omega),by cases a <;> simp⟩)

private def configs (p : CTS.Program) (b : Nat) : List (CTS.Config p) :=
  (List.ofFn (fun i : Fin p.size => i)).flatMap (fun i => (words b).map (fun u => ⟨i,u⟩))

private theorem mem_configs {b : Nat} (h : x.tape.length≤b) : x∈configs p b :=
  List.mem_flatMap.mpr ⟨x.phase,List.mem_ofFn.mpr ⟨x.phase,rfl⟩,
    List.mem_map.mpr ⟨x.tape,mem_words h,rfl⟩⟩

theorem Distinct.avoids (h : Distinct x) (v : List (CTS.Config p)) :
    ∃t,∀n≥t,iterateSource CTS.next x n∉v := by
  induction v with
  | nil => exact ⟨0,by simp⟩
  | cons y v ih =>
    obtain ⟨t,g⟩ := ih
    by_cases r : ∃i,iterateSource CTS.next x i=y
    · obtain ⟨i,rfl⟩ := r
      refine ⟨max t (i+1),fun n l e => ?_⟩
      rcases List.mem_cons.mp e with a|a
      · exact h i n (by omega) a.symm
      exact g n (by omega) a
    refine ⟨t,fun n l e => ?_⟩
    rcases List.mem_cons.mp e with a|a
    · exact r ⟨n,a⟩
    exact g n l a

theorem Distinct.escapes (h : Distinct x) : Escapes x := by
  intro b
  obtain ⟨t,g⟩ := h.avoids (configs p b)
  exact ⟨t,fun n l => Nat.lt_of_not_ge (fun a => g n l (mem_configs a))⟩

theorem Escapes.unbounded (h : Escapes x) : Unbounded x := by
  intro b
  obtain ⟨t,g⟩ := h b
  exact ⟨t,Nat.le_of_lt (g t (Nat.le_refl _))⟩

theorem Unbounded.infinite (h : Unbounded x) : ¬Halts CTS.next CTS.halted x := by
  rintro ⟨n,e⟩
  exact Nat.not_succ_le_self _ ((h (n+1)).time e)

theorem escape_iff : Escapes x ↔ Unbounded x :=
  ⟨Escapes.unbounded,fun h => h.distinct.escapes⟩

theorem distinct_iff : Distinct x ↔ Unbounded x :=
  ⟨fun h => h.escapes.unbounded,Unbounded.distinct⟩

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α) {w : List α}

theorem unbounded (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n))
    (live : ¬Halts (step c) (·=[]) w) : Unbounded (a.first c w) := by
  intro b
  apply (a.peak c ne safe b (fun v => live ⟨b,v⟩)).lower
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos w.length))
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (a.size_pos c))
        (Nat.le_mul_of_pos_left _ (by decide))))

theorem escapes (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (hw : w≠[])
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n)) :
    Escapes (a.first c w) ↔ ¬Halts (step c) (·=[]) w :=
  ⟨fun h e => h.unbounded.infinite ((a.correct c ne hw safe).mpr e),
    fun h => (a.unbounded c ne safe h).distinct.escapes⟩

end Alphabet
end Rule30.DoubleRelay.Bobbin.Track
