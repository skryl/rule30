import Rule30.MovingReelRegister

/-! A fixed stream of mode choices preserves all four recurrent
states, even when two orbits have different initial data. -/
namespace Rule30.MovingReel
open Routing.Op (LeftEq Pins preserve readied)

abbrev Modes := Nat → Bool
def select (p : Modes) : Nat → Bool
  | 0 => false
  | k+1 => p k

def write (p : Modes) (k : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => (device (select p k)).load (write p (k+1) n)

def drive (p : Modes) (k : Nat) : Row := fun i =>
  if i<0 then write p k ((-i).toNat/22+1) i else false

def lap (x : Row) (k : Nat) : Row := fun i => run x (14*k) (i-8*↑k)

def Register.current (s : Register) (p : Modes) : Nat → Register
  | 0 => s
  | k+1 => (s.current p k).next (select p k)

def Running (x : Row) (p : Modes) (s : Register) := LeftEq x (drive p 0) ∧ s.placed x

theorem write.stable (p : Modes) (k n m : Nat) :
    Pins (write p k n) (22*min n m) (write p k m) := by
  induction n generalizing k m with
  | zero => intro i u v;omega
  | succ n ih =>
    cases m with
    | zero => intro i u v;omega
    | succ m =>
      rw [write,write,show 22*min (n+1) (m+1)=22+22*min n m by omega]
      exact preserve (device.safe _) (ih (k+1) m)

theorem drive.load (p : Modes) (k : Nat) :
    LeftEq (drive p k) ((device (select p k)).load (drive p (k+1))) := by
  intro i l
  rw [drive,if_pos l,write]
  have z : Pins (write p (k+1) ((-i).toNat/22)) (22*((-i).toNat/22)) (drive p (k+1)) := by
    intro j u v
    rw [drive,if_pos v]
    exact write.stable p _ _ _ j (by omega) v
  exact preserve (device.safe _) z i (by change -(↑(22+22*((-i).toNat/22)):Int)≤i;omega) l

theorem lap.next (x : Row) (k : Nat) : lap x (k+1)=onward (lap x k) := by
  funext i
  rw [lap,onward]
  unfold lap
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega

variable {x : Row} {s t : Register} {p : Modes}

theorem Running.each (h : Running x p s) (k : Nat) :
    LeftEq (lap x k) (drive p k) ∧ (s.current p k).placed (lap x k) := by
  induction k with
  | zero =>
    rw [show lap x 0=x by funext i;simp [lap,run]]
    exact h
  | succ k ih =>
    rw [lap.next,Register.current]
    apply Register.step ih.2 (ih.1.trans (drive.load p k))
    cases k with
    | zero => intro e;contradiction
    | succ k => exact fun _ => Register.closed _ _

theorem Running.report (h : Running x p s) (k : Nat) :
    run x (14*(k+1)) (2-8*↑(k+1:Nat))=(s.current p k).answer := by
  have q := (Register.cells (h.each (k+1)).2).2.2
  rw [Register.current,Register.next] at q
  simpa only [Bool.not_not,lap] using q

theorem Running.replacement (h : Running x p s) (v : Register) :
    Running (assign x 0 v.a v.b v.c) p v := by
  constructor
  · intro i l
    rw [assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),h.1 _ l]
  have a := rawHolds (assign x 0 v.a v.b v.c)
  simp [assign] at a
  exact a

theorem preserveFour (hs : s.ok=true) (ht : t.ok=true) (p : Modes) (k : Nat) :
    s.current p k=t.current p k ↔ s=t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Register.current,Register.current]
    refine ⟨fun e => ih.mp (Register.distinct _ _ _ ?_ ?_ e),fun e => by rw [e]⟩
    · cases k with
      | zero => exact hs
      | succ k => exact Register.closed _ _
    cases k with
    | zero => exact ht
    | succ k => exact Register.closed _ _

end Rule30.MovingReel
