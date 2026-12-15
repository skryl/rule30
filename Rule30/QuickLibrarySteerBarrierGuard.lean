import Rule30.QuickLibrarySteerBarrier

/-! Joint protection of the steering front and the finite detector
history before the front has passed. Changes above the guard may
occur independently on every transition. -/
namespace Rule30.Quick.Seven.Library.Steer.Barrier

def guard (a r : Int) (t : Nat) :=
  max (boundary a t) (r+↑(limit a r)-↑t-1)

variable {x y : Row} {z : Nat → Row} {a r : Int}

theorem support (p : Present x a true) (q : Present y a true) (f : Detector)
    (h : ∀ i,f.start-↑(cutoff a f)<i → i<last f+↑(cutoff a f) → x i=y i)
    (u : Nat) : f.fires (run x u) ↔ f.fires (run y u) := by
  by_cases l : cutoff a f≤u
  · exact reads f fun i _ e => (ordinary p).identical (ordinary q) l i e
  apply reads
  intro i a b
  exact light_cone (fun j _ _ => h j (by omega) (by omega))

theorem controlled (p : Present (z 0) a true)
    (e : ∀ t i,i<guard a r t → z (t+1) i=step (z t) i) :
    Follows z a :=
  ⟨p,fun t i l => e t i (by unfold guard;omega)⟩

theorem earlier (e : ∀ t i,i<guard a r t → z (t+1) i=step (z t) i)
    (t : Nat) (i : Int) (l : i+↑t<r+↑(limit a r)) :
    z t i=run (z 0) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [e _ _ (by unfold guard;omega),run,step,step,ih _ (by omega),ih i (by omega),
      ih (i+1) (by omega)]

theorem protectedSide (p : Present (z 0) a true)
    (e : ∀ t i,i<guard a r t → z (t+1) i=step (z t) i) :
    ∀ t,∀ i≤r,z t i=run (z 0) t i := by
  intro t i hi
  by_cases l : limit a r≤t
  · exact (controlled p e).identical (ordinary p) l i hi
  exact earlier e t i (by omega)

theorem unaffected (p : Present (z 0) a true) (f : Detector)
    (e : ∀ t i,i<guard a (last f) t → z (t+1) i=step (z t) i) :
    ∀ t,f.fires (z t) ↔ f.fires (run (z 0) t) :=
  fun t => reads f (fun i _ l => protectedSide p e t i l)

def check (f : Detector) (x : Row) :=
  (List.finRange f.pattern.length).all fun i => x (f.start+↑i.val)==f.pattern.get i

def search (f : Detector) (a : Int) (x : Row) :=
  (List.range (cutoff a f+137)).any fun t => check f (run x t)

theorem tested (f : Detector) (x : Row) : check f x=true ↔ f.fires x := by
  simp [check,List.all_eq_true,List.finRange,Detector.fires]

theorem decision (p : Present x a true) (f : Detector) :
    search f a x=true ↔ f.eventually x := by
  simp [search,List.any_eq_true,tested,finite p f]

end Rule30.Quick.Seven.Library.Steer.Barrier
