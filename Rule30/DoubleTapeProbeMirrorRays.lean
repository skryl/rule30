import Rule30.DoubleTapeProbeMirror

/-! Calibration by first changes of the actual row. The positions
remain fixed throughout any uninterrupted run, including after many
complete turns. No knowledge of prior commands is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
open Ruler
set_option Elab.async false

def bound (z : Memory) (k : Nat) := (-7-(advance z (radix k)).edge).toNat
def diff (z : Memory) (k i : Nat) :=
  (advance z (radix k)).cells (ray i) ^^ z.cells (ray i)
def depth (z : Memory) (k : Nat) := Odometer.first (diff z k) (bound z k)
def tap (z : Memory) (k : Nat) := ray (depth z k)

variable {z : Memory}

theorem Valid.restore (h : Valid z) (n : Nat) (j : Int) (lo : -6≤j) :
    (advance z (8*n)).cells j=z.cells j := by
  obtain ⟨d,w⟩ := h.ready
  have e : Octet.after (pin z) d (8*n)=d := by
    apply Fin.ext
    cases pin z <;> simp [Octet.after] <;> omega
  have a := w.successive (by decide) (8*n)
  rw [e] at a
  have f := a (j+6).toNat
  have g := w (j+6).toNat
  rw [show (-6:Int)+↑(j+6).toNat=j by omega] at f g
  exact f.trans g.symm

theorem Valid.bound (h : Valid z) (k : Nat) :
    diff z k (Mirror.bound z k)=true := by
  have m : (advance z (radix k)).edge≤ -7 ∧ (advance z (radix k)).edge<z.edge := by
    have l := radix.min k
    have e := h.left
    dsimp only [advance]
    omega
  have r : ray (Mirror.bound z k)=(advance z (radix k)).edge := by
    unfold ray Mirror.bound
    omega
  rw [diff,r,(h.after _).edge.1,h.edge.2 _ m.2]
  rfl

theorem Valid.change (h : Valid z) (k : Nat) :
    Rightmost (advance z (radix k)).cells z.cells (tap z k) := by
  obtain ⟨_,g,e⟩ := Odometer.first_spec (diff z k) (Mirror.bound z k)
  constructor
  · intro f
    have a : diff z k (depth z k)=false := by unfold tap at f;simp [diff,f]
    rw [show depth z k=Mirror.bound z k from e a,h.bound] at a
    contradiction
  intro j l
  by_cases hi : -6≤j
  · exact h.restore _ _ hi
  have q := g (-7-j).toNat (by unfold tap ray depth at l;omega)
  simpa [diff,Odometer.blank,show ray (-7-j).toNat=j by unfold ray;omega] using q

theorem Valid.rays (h : Valid z) : Transit.Front.Rays z.cells 2048 (tap z) := by
  intro k
  have r := h.change k
  dsimp only [advance] at r
  rw [radix,←Nat.mul_assoc] at r
  exact r

theorem Valid.stable (h : Valid z) (n k : Nat) :
    tap (advance z n) k=tap z k := by
  have l := (h.after n).change k
  have p := Ruler.front (h.change k) (256*n)
  change Rightmost (advance (advance z (radix k)) n).cells (advance z n).cells _ at p
  rw [←advance.add,Nat.add_comm,advance.add] at p
  exact l.unique p

theorem Valid.flip (h : Valid z) (s k : Nat) :
    (advance z (s+radix k)).cells (tap z k)= !(advance z s).cells (tap z k) := by
  rw [advance.add,←h.stable s k]
  exact (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ ((h.after _).change _).1

theorem Valid.parity (h : Valid z) (s k n : Nat) :
    (advance z (s+radix k*n)).cells (tap z k)=
      ((advance z s).cells (tap z k) ^^ decide (n%2=1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h.flip,ih]
    by_cases q : n%2=1
    · rw [decide_eq_true q,decide_eq_false (by omega)]
      simp
    rw [decide_eq_false q,decide_eq_true (by omega)]
    simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
