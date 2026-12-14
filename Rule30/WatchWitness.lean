import Rule30.WatchTreePace

/-!
One fixed payload gives thirteen different first reports, followed by
permanent silence at every greater depth. This smaller example requires
only the pace certificate.
-/
namespace Rule30.Watched.Control.Edge.Descent.Witness

def payload : Nat := 0xf4ab6c27b06eee27

/-- Times in four-tick passes, indexed by the number of initial blocks. -/
def dates (i : Nat) : Nat :=
  [0,8,19,32,45,58,71,84,97,110,123,134,145][i]?.getD 0

private def trace : Nat → Nat × Nat
  | 0 => (payload,0)
  | n+1 => let (z,r) := trace n; (drift z,r+cost z)

private theorem agree (n : Nat) :
    trace n=(word payload n,spent payload n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace,ih,word,spent]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 15000 in
private theorem values : ∀ i : Fin 13,
    (trace (dates i.val)).2=i.val ∧ (trace (dates i.val)).1.testBit 0=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 15000 in
private theorem closed : (trace 150).2=13 ∧ Tree.clockPace.rank (trace 150).1=0 := by
  decide +kernel

theorem hit (i : Nat) (h : i<13) :
    First (seed (i,payload)) (4*dates i) := by
  have a := values ⟨i,h⟩
  rw [agree] at a
  exact (first _ _ _).mpr ⟨dates i,rfl,a⟩

theorem last : ¬alarm.eventually (seed (13,payload)) := by
  have h := closed
  rw [agree] at h
  obtain ⟨a,b⟩ := h
  change spent payload 150=13 at a
  have g := track (Nat.le_of_eq a)
  rw [a,Nat.sub_self] at g
  intro r
  have pos := Tree.clockPace.positive (x:=word payload 150) (g.eventual.mp r)
  exact Nat.ne_of_gt pos b

theorem threshold (d : Nat) :
    alarm.eventually (seed (d,payload)) ↔ d<13 := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨i,q⟩ := (reports _ _).mp h
    exact last ((reports _ _).mpr ⟨i,Nat.lt_of_le_of_lt le q⟩)
  exact fun h => ⟨_,(hit d h).1⟩

end Rule30.Watched.Control.Edge.Descent.Witness
