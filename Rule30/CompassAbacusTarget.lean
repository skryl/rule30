import Rule30.CompassAbacusOrbit
import Rule30.CompassQueueMarked

/-!
A single reserved mark for each compiled table. The table and the
two Queue observer dimensions are independent of both counters.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Abacus

theorem ruleBound (p : Program) (i r k : Nat) :
    (rule p i r k).length≤3*period p := by
  have a := lap_min p
  have q := room p ((fetch p i).branch r) 0 (by decide)
  have f : (datum p).length=lap p := by simp [datum,zeros];omega
  have g : (payload p).length=period p := by
    have := period_pos p
    simp [payload,zeros];omega
  match k with
  | 0 =>
    rw [rule,trailer]
    split
    · simp [fuse,zeros];unfold period at *;omega
    simp [guard,zeros,dest];unfold period at *;omega
  | 1 =>
    rw [rule,span,g]
    apply Nat.mul_le_mul_right
    cases fetch p i with
    | stop => simp [Op.digit]
    | inc b _ | dec b _ _ => cases b <;> simp [Op.digit] <;> split <;> omega
  | 2 =>
    rw [rule,span,f]
    have m : (fetch p i).factor r≤3 := by
      cases fetch p i with
      | stop | inc => simp [Op.factor]
      | dec b _ _ => cases b <;> simp [Op.factor] <;> split <;> omega
    have := Nat.mul_le_mul_right (lap p) m
    unfold period
    omega
  | _+3 =>
    simp only [rule,List.length_append,span,f]
    have m : (fetch p i).residual r≤2 := by
      cases fetch p i with
      | stop | inc => simp [Op.residual]
      | dec b _ _ => cases b <;> simp [Op.residual] <;> omega
    have := Nat.mul_le_mul_right (lap p) m
    rw [show ender.length=2 by rfl]
    unfold period
    omega

def target (p : Program) : Plan.Target where
  prog := compile p
  mark := ⟨period p-1,by change _<period p;have := period_pos p;omega⟩
  width := 3*period p
  expands := by have := period_pos p;omega
  fits := by
    intro i
    change (table p i.val).length≤_
    unfold table
    dsimp only
    split
    · apply ruleBound
    exact Nat.zero_le _

theorem designated (p : Program) (c : Config p) :
    (target p).marked c ↔ signal c := by
  have := period_pos p
  unfold Plan.Target.marked signal
  rw [Fin.ext_iff]
  change (c.phase.val=period p-1 ∧ _) ↔ _
  apply and_congr_left;intro;omega

def row (p : Program) (s : State) := (Queue.code (compile p)).row (input p s)

def header (p : Program) := (Queue.data (compile p)).length

theorem trial (p : Program) (s : State) :
    Halts (step p) (stopped p) s ↔
      ∃ t, Queue.trial (period p) (header p) (row p s) t=true :=
  (exhaustion p s).trans (Queue.exactTrial (compile p) (input p s))

theorem announce (p : Program) (s : State) :
    Halts (step p) (stopped p) s ↔
      ∃ t, Queue.announce (period p) (header p) (period p-1) (row p s) t=true := by
  rw [marked]
  apply Iff.trans _ (Queue.marked (target p) (input p s))
  unfold Halts
  exact exists_congr fun n => (designated p (trace p s n)).symm

end Rule30.Rotor.Front.Pair.Compass.Abacus
