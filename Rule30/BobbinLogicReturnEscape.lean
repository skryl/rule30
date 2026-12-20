import Rule30.BobbinLogicReturnInverse

/-! A uniform decrement with a productive unit forces unbounded active
memory on every starting value, even zero. More precisely, all
later checkpoints eventually leave every finite action family. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
open Action (act below rep)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable {f : Format} {h m n : Nat}

def term (f : Format) (h n i : Nat) :=
  (turns (f.state n) (h*n+h*(5^h*i))).ones

theorem close (c : Counts f h) (n : Nat) :
    Alike (turns (f.state n) (h*n)) (f.state 0) := by
  induction n with
  | zero => rw [Nat.mul_zero,turns]; exact Alike.refl _
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (h*n) h,turns.add]
    exact ((c _).future _).trans ih

theorem later (c : Counts f h) (p : 0<Energy.mass f.u) (n : Nat) {i j : Nat}
    (e : i<j) : ¬Same (term f h n i) (term f h n j) := by
  intro q
  have g (k : Nat) : Same (term f h n k) (residual f h (5^h*k)) := by
    rw [term,turns.add]
    exact ((close c n).future _).2
  have a := ((g i).symm.trans q).trans (g j)
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt e)
  have u := repeatQuiet f h j
  rw [r,Nat.mul_add] at u a
  exact distinct c p (repeatQuiet f h i) u
    (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) a

theorem avoids (c : Counts f h) (p : 0<Energy.mass f.u) (n : Nat) (rows : List Tape) :
    ∃b,∀i,b≤i → ∀w∈rows,¬Same (term f h n i) w := by
  induction rows with
  | nil => exact ⟨0,by simp⟩
  | cons w ws ih =>
    obtain ⟨b,r⟩ := ih
    by_cases e : ∃k,Same (term f h n k) w
    · obtain ⟨k,u⟩ := e
      refine ⟨b+k+1,fun i z v m t => ?_⟩
      rcases List.mem_cons.mp m with rfl|f
      · exact later c p n (by omega : k<i) (u.trans t.symm)
      exact r i (by omega) v f t
    refine ⟨b,fun i z v m t => ?_⟩
    rcases List.mem_cons.mp m with rfl|f
    · exact e ⟨i,t⟩
    exact r i z v f t

def short : Nat → List Tape
  | 0 => [[]]
  | k+1 => []::([0,1,2,3,4] : Tape).flatMap fun d => (short k).map (List.cons d)

theorem listed {k : Nat} {w : Tape} (h : w.length≤k) : w ∈ short k := by
  induction k generalizing w with
  | zero => rw [show w=[] from List.eq_nil_of_length_eq_zero (by omega)]; exact List.Mem.head _
  | succ k ih =>
    rw [short,List.mem_cons]
    cases w with
    | nil => exact Or.inl rfl
    | cons d w =>
      rw [List.length_cons] at h
      exact Or.inr (List.mem_flatMap.mpr ⟨d,
        (show ∀d : Digit,d ∈ ([0,1,2,3,4] : Tape) by decide) d,
        List.mem_map.mpr ⟨w,ih (by omega),rfl⟩⟩)

theorem escapes (c : Counts f h) (p : 0<Energy.mass f.u) (n k : Nat) :
    ∃b,∀i,b≤i → ∀w,Same (term f h n i) w → k<w.length := by
  obtain ⟨b,e⟩ := avoids c p n (short k)
  exact ⟨b,fun i z w a => Nat.lt_of_not_le (fun u => e i z w (listed u) a)⟩

theorem large (c : Counts f h) (p : 0<Energy.mass f.u) (n k : Nat) :
    ∃b,∀i,b≤i → k<(term f h n i).length := by
  obtain ⟨b,e⟩ := escapes c p n k
  exact ⟨b,fun i z => e i z _ (Same.refl _)⟩

theorem positive (c : Counts f h) (p : 0<Energy.mass f.u) : 0<h := by
  by_cases g : h=0
  · subst h
    apply False.elim
    apply later c p 0 (by decide : 0<1)
    simp only [term,Nat.zero_mul]
    exact Same.refl _
  omega

theorem never (c : Counts f h) (p : 0<Energy.mass f.u) (n : Nat) :
    ¬drains (f.state n) := by
  rw [Depth.drop _ (h*n),(close c n).iff]
  exact noDrain c p (positive c p)

theorem binary (c : Counts f h) (p : 0<Energy.mass f.u) (n i : Nat) :
    line source (Energy.literal f.p (f.word n)) i≠[] := by
  intro a
  have e := (Fifo.halt _).mp ⟨i,a⟩
  rw [Energy.install] at e
  exact never c p n e

/-- A unit with no productive high is already invisible in groups
of five, independently of any proposed countdown. -/
theorem inert (p : Energy.mass f.u=0) (n : Nat) :
    Alike (f.state (5+n)) (f.state n) := by
  refine ⟨rfl,fun s => ?_⟩
  have e (s : Tape) : act (rep f.u 5) s=s := by
    cases s with
    | nil => rfl
    | cons i s =>
      rw [Action.rep.first]
      have a : Energy.mass (rep f.u 5)=0 := by rw [Energy.mass.repEq,p,Nat.mul_zero]
      change i::act (Branch.sec (rep f.u 5) i) s=_
      rw [Energy.dead a,Action.none]
  change act (f.word (5+n)) s=act (f.word n) s
  simp only [Format.word,Action.rep.add,Action.append,e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
