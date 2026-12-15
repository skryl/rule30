import Rule30.WatchHeadCanalSluiceSource

/-! An empty strip transmits its eastern neighbor at full speed.
All later cells strictly east of the moving front are unrestricted.
This also covers arbitrary replacements on every tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open ForwardLoom.Scale (detector)

def Clear (x : Row) (p : Int) (d : Nat) :=
  ∀ i,p-2*↑d≤i → i<p → x i=false

def Front (y : Nat → Row) (p : Int) (d : Nat) :=
  ∀ t<d,∀ i≤p-↑(t+1),y (t+1) i=Rule30.step (y t) i

variable {x : Row} {y : Nat → Row} {p : Int} {d : Nat}

theorem ordinary (x : Row) (p : Int) (d : Nat) : Front (run x) p d :=
  fun _ _ _ _ => rfl

theorem Front.west (q : Front y p d) (e : ∀i<p,y 0 i=x i)
    (t : Nat) (h : t≤d) (i : Int) (a : i<p-↑t) : y t i=run x t i := by
  induction t generalizing i with
  | zero => exact e i (by omega)
  | succ t ih =>
    rw [q _ h _ (by omega),run,Rule30.step,Rule30.step,
      ih (by omega) _ (by omega),ih (by omega) _ (by omega),ih (by omega) _ (by omega)]

theorem Front.east (q : Front y p d) (e : Clear (y 0) p d)
    (t : Nat) (h : t≤d) :
    Clear (y t) (p-↑t) (d-t) ∧ y t (p-↑t)=y 0 p := by
  induction t with
  | zero => simpa using And.intro e (Eq.refl (y 0 p))
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    constructor
    · intro i il ir
      rw [q _ h _ (by omega),Rule30.step,
        a _ (by omega) (by omega),a _ (by omega) (by omega),a _ (by omega) (by omega)]
      rfl
    rw [q _ h _ (by omega),Rule30.step,a _ (by omega) (by omega),
      a _ (by omega) (by omega),show p-↑(t+1)+1=p-↑t by omega,b]
    cases y 0 p <;> rfl

theorem Front.transmit (q : Front y p d) (e : ∀i<p,y 0 i=x i) (c : Clear x p d) :
    y d (p-↑d)=y 0 p :=
  (q.east (fun i a b => (e i b).trans (c i a b)) d (by omega)).2

theorem Front.shadow (q : Front y p d) (e : ∀i<p,y 0 i=x i)
    (l : ↑d<p) (t : Nat) (h : t≤d) :
    detector.fires (y t) ↔ detector.fires (run x t) := by
  have g (j : Fin detector.pattern.length) : y t (detector.start+↑j.val)=
      run x t (detector.start+↑j.val) := by
    apply q.west e t h
    have a : j.val<65 := by simpa [detector] using j.isLt
    change (-64:Int)+↑j.val<_
    omega
  constructor
  · intro a j
    rw [←g];exact a j
  intro a j
  rw [g];exact a j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
