import Rule30.CompassBellApertureSevenSoundPortRivetFreeRange

/-!
Two columns suffice to recover every cell to their west, one
level of time for each step. Hence two live inputs, even sampled
at unrelated times, cannot give matching long movies at different
nonnegative positions. This is a constraint on repeaters, not an
additional detector or an assumption on the eastern data.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Free.Range
open Watched.Control (push)

def view (x : Row) (t : Nat) (i : Int) := (run x t i,run x t (i+1))

theorem previous (x : Row) (t : Nat) (i : Int) :
    view x t (i-1)=push (view x (t+1) i).1 (view x t i) := by
  simp only [view,run,Rule30.step,push,localRule,show i-1+1=i by omega]
  cases run x t (i-1) <;> cases run x t i <;> cases run x t (i+1) <;> rfl

variable {x y : Row} {s t a b l : Nat} {i j : Int}

theorem recover (q : ∀u≤l, view x (s+u) i=view y (t+u) j)
    (d u : Nat) (v : d+u≤l) :
    view x (s+u) (i-↑d)=view y (t+u) (j-↑d) := by
  induction d generalizing u with
  | zero => simpa using q u (by omega)
  | succ d ih =>
    rw [show i-↑(d+1:Nat)=i-↑d-1 by omega,show j-↑(d+1:Nat)=j-↑d-1 by omega,
      previous,previous y,Nat.add_assoc,Nat.add_assoc,ih _ (by omega),ih _ (by omega)]

/-- The observation includes both endpoints, t through t+b+6514. -/
def width (b : Nat) := b+6514

theorem different (hx : Live x) (hy : Live y) (e : a<b) (s t : Nat) :
    ¬∀u≤width b, view x (s+u) a=view y (t+u) b := by
  intro q
  let u := (41-t%26)%26
  have k : (t+u)%26=15 := by unfold u;omega
  have r := congrArg Prod.fst (recover q (b+4045) u (by unfold u width;omega))
  have z := congrArg Prod.fst (recover q (b+6489) u (by unfold u width;omega))
  simp only [view,show (a:Int)-↑(b+4045:Nat)= -4045-↑(b-a:Nat) by omega,
    show (b:Int)-↑(b+4045:Nat)= -4045 by omega] at r
  simp only [view,show (a:Int)-↑(b+6489:Nat)= -6489-↑(b-a:Nat) by omega,
    show (b:Int)-↑(b+6489:Nat)= -6489 by omega] at z
  exact (hy.edge (t+u)).mpr k
    (r.symm.trans ((hx.deep (s+u) (b-a) (by omega)).trans z))

theorem unique (hx : Live x) (hy : Live y)
    (q : ∀u≤width (max a b), view x (s+u) a=view y (t+u) b) : a=b := by
  rcases Nat.lt_trichotomy a b with e|e|e
  · rw [show max a b=b by omega] at q
    exact False.elim (different hx hy e s t q)
  · exact e
  rw [show max a b=a by omega] at q
  exact False.elim (different hy hx e t s (fun u g => (q u g).symm))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Free.Range
