import Rule30.DoubleTapeProbeSupply

/-! Four input combinations at each scale, infinitely often. A
trial is just a date on the original row. Rays strictly above
the receiver are held fixed while its old value is selected. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
open Ruler
set_option Elab.async false

def date (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) (b d : Bool) (m : Nat) :=
  start x p r k b+time p (k+1)*((d ^^ prior x p r k).toNat+2*m)

def trial (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) (b d : Bool) (m : Nat) :=
  frame x (date x p r k b d m)

variable {x : Row} {p : Nat} {r : Nat → Int}

theorem date.next (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) (b d : Bool) (m : Nat) :
    date x p r k b d (m+1)=date x p r k b d m+time p (k+2) := by
  rw [date,date,time.next p (k+1),Nat.mul_succ,←Nat.add_assoc _ _ 2,Nat.mul_add _ _ 2,
    Nat.mul_two,Nat.add_assoc]

theorem trial.first (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) (b : Bool) :
    trial x p r k b (prior x p r k) 0=openRow x p r k b := by
  simp [trial,date,openRow]

theorem Driver.trace (h : Driver x p r) (k : Nat) (b d : Bool) (m t : Nat) :
    let v := frame (trial x p r k b d m) t
    let z := frame (openRow x p r k b) t
    (∀ j>r (k+1), v j=z j) ∧ v (r (k+1))=(z (r (k+1)) ^^ (d ^^ prior x p r k)) := by
  induction m with
  | zero =>
    simp only [trial,date,Nat.mul_zero,Nat.add_zero,openRow,←Ruler.add]
    cases d ^^ prior x p r k
    · simp
    rw [show Bool.toNat true=1 by rfl]
    rw [Nat.mul_one,Nat.add_right_comm]
    exact ⟨(h.rays.shift _ _).2,by rw [time,h.rays.flip,Bool.xor_true]⟩
  | succ m ih =>
    dsimp only [trial] at ih ⊢
    rw [date.next,←Ruler.add,Nat.add_right_comm]
    rw [←Ruler.add] at ih
    have eq := (h.rays.shift (k+2) (date x p r k b d m+t)).2
    have g := h.rays.lower (k+1)
    exact ⟨fun j hi => (eq j (Int.lt_trans g hi)).trans (ih.1 _ hi),
      (eq _ g).trans ih.2⟩

theorem Driver.pair (h : Driver x p r) (k : Nat) (b d : Bool) (m : Nat) :
    let z := trial x p r k b d m
    z (r k)=b ∧ z (r (k+1))=d ∧
    frame z (time p k) (r k)= !b ∧
    frame z (time p k) (r (k+1))=(d ^^ b ^^ prior x p r k) := by
  have w := h.transfer k b
  have a := h.trace k b d m 0
  rw [Ruler.origin,Ruler.origin] at a
  have f := h.trace k b d m (time p k)
  refine ⟨(a.1 _ (h.rays.lower k)).trans w.1,?_,
    (f.1 _ (h.rays.lower k)).trans w.2.2.1,?_⟩
  · rw [a.2,w.2.1]
    cases d <;> cases prior x p r k <;> decide
  rw [f.2,w.2.2.2]
  cases b <;> cases d <;> cases prior x p r k <;> decide

theorem Driver.trialContact (h : Driver x p r) (k : Nat) (d : Bool) (m : Nat) :
    Contact (trial x p r k true d m) (trial x p r k false d m)
      (r (k+1)) (time p k) (Supply.contact x p r k) := by
  have c := h.contact k
  refine ⟨c.before,?_,?_,?_⟩
  · rw [(h.trace ..).2,(h.trace ..).2,c.same]
  · rw [gate,gate,(h.trace ..).1 _ (by omega),(h.trace ..).1 _ (by omega),
      (h.trace ..).1 _ (by omega),(h.trace ..).1 _ (by omega)]
    exact c.active
  intro s lo hi
  rw [(h.trace ..).2,(h.trace ..).2]
  exact (show ∀ a b q : Bool, a≠b → (a ^^ q)≠(b ^^ q) by decide) _ _ _ (c.split s lo hi)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
