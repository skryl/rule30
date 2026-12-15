import Rule30.ForwardLoomFields

/-!
The same local decrement works at every jointly positive generation.
At a boundary the east front still has 64 ticks left or the west
front has deployed its shield. The latter class can merge permanently
silent continuations. It does not decode their remaining tapes.
-/
namespace Rule30.ForwardLoom.Shutter
open Quick.Seven.Library.Steer (Present)
open Rotor.Front.Pair.Compass

abbrev table := Trim.exampleTable
abbrev Frame := table.Frame
abbrev view := Triad.view table rfl

/-- The nearest ones on the two sides determine both counters. -/
theorem unique {n m n' m' : Nat} {x : Row}
    (h : Counters x n m) (g : Counters x n' m') : n=n' ∧ m=m' := by
  unfold Counters arrive closeAt at h g
  obtain ⟨a,b,c⟩ := h.fronts (by omega)
  obtain ⟨d,e,f⟩ := g.fronts (by omega)
  constructor
  · rcases Nat.lt_trichotomy n n' with v|v|v
    · rw [e _ (by omega) (by omega)] at c
      contradiction
    · exact v
    rw [b _ (by omega) (by omega)] at f
    contradiction
  rcases Nat.lt_trichotomy m m' with v|v|v
  · rw [e _ (by omega) (by omega)] at a
    contradiction
  · exact v
  rw [b _ (by omega) (by omega)] at d
  contradiction

/-- Current commitments only. The last clause groups the quiet source
suffixes after the western front wins. The indices in this clause
belong to the invariant, with no role in the detector. -/
inductive Rel : Frame → Row → Prop
  | live {s x n m} (levels : view s=Source.state n m) (physical : Counters x n m) : Rel s x
  | report {s x m} (mark : table.reports s) (east : Waiting x (closeAt m) 64) : Rel s x
  | closed {s x n i y}
      (levels : view s=iterateSource (Triad.step Trim.exampleCode) (Source.state n 0) (i+1))
      (block : Present y (-31) true) (motion : x=run y (137*i)) : Rel s x

theorem init (n m : Nat) :
    Rel (table.start (Source.tape n m)) (reader.row (Source.tape n m)) := by
  rw [row]
  exact .live (Source.start _ _) (installed (by omega) (by omega))

private theorem readout (s : Frame) : table.reports s ↔ Triad.marked (view s) :=
  Triad.hits table rfl s 0

private theorem after {S : Type} (f : S → S) (x : S) (i : Nat) :
    f (iterateSource f x i)=iterateSource f x (i+1) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih _

variable {s : Frame} {x : Row}

theorem finish (r : Rel s x) (mark : table.reports s) : First x 64 := by
  rw [readout] at mark
  cases r with
  | live e h =>
    rw [e] at mark
    exact False.elim (Source.clean _ _ mark)
  | report _ h => exact h.early (by dsimp [closeAt];omega)
  | closed e _ _ =>
    rw [e] at mark
    exact False.elim (Source.blocked _ ⟨_,mark⟩)

theorem transfer (r : Rel s x) (silent : ¬table.reports s) :
    Rel (table.advance s) (run x 137) ∧ ∀ j<137, ¬detector.fires (run x j) := by
  have change (u : Frame) :
      view (table.advance u)=Triad.step Trim.exampleCode (view u) :=
    Triad.nextView table rfl u
  cases r with
  | report e _ => contradiction
  | @closed n i y e g f =>
    subst x
    refine ⟨.closed (n:=n) (i:=i+1) ?_ g ?_,?_⟩
    · rw [change,e,after (Triad.step Trim.exampleCode)]
    · rw [←run_add,Nat.mul_succ]
    intro j _
    rw [←run_add]
    exact sealed g _
  | @live n m e h =>
    have before (j : Nat) (hj : j<137) : ¬detector.fires (run x j) :=
      Waiting.before h _ (by dsimp [closeAt];omega) (by dsimp [arrive];omega)
    refine ⟨?_,before⟩
    cases m with
    | zero =>
      have q := Waiting.advance h 137 (by decide)
        (by dsimp [arrive];omega) (by dsimp [arrive,closeAt];omega)
      have g := q.close (by dsimp [arrive];omega)
      exact .closed (n:=n) (i:=0) (by rw [change,e];rfl) g (by rw [Nat.mul_zero,run])
    | succ m =>
      cases n with
      | zero =>
        apply Rel.report (m:=m)
        · rw [readout,change,e]
          exact Source.generated m
        have q := Waiting.advance h 137 (by dsimp [closeAt];omega)
          (by decide) (by dsimp [closeAt,arrive];omega)
        rw [show closeAt (m+1)-137=closeAt m by dsimp [closeAt];omega] at q
        exact q
      | succ n =>
        have q := (h.sub 1 (by omega) (by omega)).1
        exact .live (by rw [change,e,Source.descend,Nat.add_sub_cancel,Nat.add_sub_cancel]) q

def simulation : Simulation table.advance table.reports detector where
  Rel := Rel
  finish h e := ⟨64,(finish h e).1⟩
  advance h e := ⟨137,by decide,transfer h e⟩

theorem equivalence (n m : Nat) :
    Halts CTS.next table.marked (CTS.initial table.prog (Source.tape n m)) ↔
      detector.eventually (reader.row (Source.tape n m)) := by
  rw [←table.source_start,table.reach_iff]
  exact simulation.correct (init n m)


private theorem leftOver (c : CTS.Config table.prog) (t : Nat) :
    c.tape.length≤(iterateSource CTS.next c t).tape.length+t := by
  induction t generalizing c with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have q := ih (CTS.next c)
    have rem : c.tape.length≤(CTS.next c).tape.length+1 := by
      obtain ⟨j,w⟩ := c
      cases w with
      | nil => simp
      | cons a w => cases a <;> simp [CTS.next]
    rw [iterateSource]
    omega

private theorem forever (s : Frame)
    (pos : ∀ i, 0<(table.source (iterateSource table.advance s i)).tape.length)
    (t : Nat) : 0<(iterateSource CTS.next (table.source s) t).tape.length := by
  induction t using Nat.strongRecOn generalizing s with
  | ind t ih =>
    let k := (table.source s).tape.length
    have gt : 0<k := pos 0
    by_cases lo : t<k
    · have e := leftOver (table.source s) t
      unfold k at lo
      omega
    have add (c : CTS.Config table.prog) (i j : Nat) :
        iterateSource CTS.next c (i+j)=iterateSource CTS.next (iterateSource CTS.next c i) j := by
      induction i generalizing c with
      | zero => rw [Nat.zero_add];rfl
      | succ i g => rw [Nat.succ_add];exact g _
    rw [show t=k+(t-k) by omega,add]
    have e : iterateSource CTS.next (table.source s) k=table.source (table.advance s) :=
      (table.pass_spec s).1
    rw [e]
    exact ih (t-k) (by omega) (table.advance s) (fun i => pos (i+1))

/-- On ties even the original uncompressed tag process never empties. -/
theorem unending (n t : Nat) :
    0<(iterateSource CTS.next (CTS.initial table.prog (Source.tape n n)) t).tape.length := by
  rw [←table.source_start]
  apply forever
  intro i
  let s := iterateSource table.advance (table.start (Source.tape n n)) i
  have data : (view s).2≠[] := by
    by_cases lo : i≤n
    · have e : view s=Source.state (n-i) (n-i) := (synchronized n n i lo lo).1
      rw [e]
      intro nil
      have z : (Trim.level 0 (n-i)).length+(Source.side (n-i)).length=0 := by
        rw [←List.length_append]
        exact congrArg List.length nil
      rw [Trim.sizeLevel] at z
      have := Nat.pow_pos (by decide : 0<4) (n:=n-i)
      omega
    have e : view s=(1,[1,1,1]) := by
      unfold s
      rw [show i=n+1+(i-(n+1)) by omega]
      exact tie n _
    rw [e]
    decide
  change 0<(Plan.erase s.cells).length
  apply Nat.pos_of_ne_zero
  intro z
  apply data
  rw [view,Triad.view,List.length_eq_zero_iff.mp z]
  rfl

/-- The nonregularity is already present in the literal tapes,
even for a reader required to work only on the indicated family. -/
theorem source_states {S : Type} (initial : S) (move : S → Bool → S) (done : S → Bool)
    (ok : ∀ n m, done ((Source.tape n m).foldl move initial)=true ↔
      Trim.fires (Source.tape n m)) :
    ∃ f : Nat → S, ∀ i j, f i=f j → i=j := by
  let f := fun n => (Trim.input (Trim.level 0 n)).foldl move initial
  have apart (i j : Nat) (e : i<j) (same : f i=f j) : False := by
    have x := (ok i j).mpr ((Source.exact i j).mpr e)
    rw [Source.tape,List.foldl_append,List.foldl_append] at x
    unfold f at same
    rw [same] at x
    apply Nat.lt_irrefl j
    apply (Source.exact j j).mp
    apply (ok j j).mp
    rw [Source.tape,List.foldl_append,List.foldl_append]
    exact x
  refine ⟨f,?_⟩
  intro i j same
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (apart i j h same)
  · exact h
  exact False.elim (apart j i h same.symm)

end Rule30.ForwardLoom.Shutter
