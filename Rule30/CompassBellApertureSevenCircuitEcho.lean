import Rule30.CompassBellApertureSevenCircuitControl

/-!
A single intervention at offset 48 can be followed through several
later calculations. The same computed bit arrives intact at offset
60. At offset 61 its effect depends on the original data.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop
open PairGate (Gate)
open FeedRail

def block (s : Row) (c : Int) (x : Nat) :=
  ∀ i : Nat,i<30 → s (c+1+↑i)=x.testBit i

def onward (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => Watched.tick false (onward x n)

theorem interior {s : Row} {c : Int} {x : Nat} (h : block s c x)
    (n i : Nat) (p : n≤i) (q : i+n<30) :
    run s n (c+1+↑i)=(onward x n).testBit i := by
  induction n generalizing i with
  | zero => exact h _ q
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [run,step,onward,Watched.tick_next,
        show c+1+↑(i+1:Nat)-1=c+1+↑i by omega,
        show c+1+↑(i+1:Nat)+1=c+1+↑(i+2:Nat) by omega,
        ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

def baseline (a b : Bool) := (entry 4 a b).word

theorem window (N n : Nat) (a b : Bool) (u : n<N) :
    block (run (flight N a b) (time n+48)) (15*↑(N-n-1:Nat)) (baseline a b) := by
  let r := N-n-1
  have eq : flight N a b=shift (15*r) (flight (n+1) a b) := by
    have h := shifted n r a b
    rw [show n+1+r=N by unfold r;omega] at h
    exact h
  intro i p
  rw [eq,moved,shift,show (15*↑(N-n-1:Nat)+1+↑i-↑(15*r:Nat):Int)=1+↑i by unfold r;omega]
  have l : 30≤(entry 4 a b).span := by cases a <;> cases b <;> decide +kernel
  exact inspection n 4 a b i (by omega)

theorem preparedWindow (N n : Nat) (g : Gate) (a b : Bool) (u : n<N) :
    block (run (initial N g a b) (time n+48)) (15*↑(N-n-1:Nat)) (baseline a b) := by
  intro i p
  rw [shared N g a b _ (by unfold time;omega) _ (by omega) (.inl (by omega))]
  exact window N n a b u _ p

theorem flipped {s : Row} {c : Int} {a b : Bool}
    (h : block s c (baseline a b)) (f : Bool) :
    block (change s (c+15) f) c (edited 4 a b f) := by
  intro i p
  cases f
  · exact h _ p
  simp only [change,flip,if_true,edited,Nat.testBit_xor,Nat.testBit_two_pow,h i p]
  change (if c+1+↑i=c+15 then !(baseline a b).testBit i else (baseline a b).testBit i)=
    ((baseline a b).testBit i ^^ decide (14=i))
  by_cases u : i=14
  · subst i;rw [if_pos (by omega)];simp
  rw [if_neg (by omega),decide_eq_false (by omega : ¬14=i)]
  simp

def affected (a b f : Bool) := b ^^ (f && (a || !b))

set_option maxHeartbeats 6000000 in
theorem chart (a b f : Bool) :
    let x := edited 4 a b f
    (onward x 1).testBit 15=(a ^^ f) ∧
    (onward x 2).testBit 16=(first a b ^^ f) ∧
    (onward x 12).testBit 17=(first a b ^^ f) ∧
    (onward x 13).testBit 16=affected a b f := by
  cases a <;> cases b <;> cases f <;> decide +kernel

theorem echo {s : Row} {c : Int} {a b : Bool}
    (h : block s c (baseline a b)) (f : Bool) :
    let y := change s (c+15) f
    run y 1 (c+16)=(a ^^ f) ∧
    run y 2 (c+17)=(first a b ^^ f) ∧
    run y 12 (c+18)=(first a b ^^ f) ∧
    run y 13 (c+17)=affected a b f := by
  have z := flipped h f
  obtain ⟨p,q,r,t⟩ := chart a b f
  dsimp only
  rw [show c+16=c+1+↑(15:Nat) by omega,
    show c+17=c+1+↑(16:Nat) by omega,show c+18=c+1+↑(17:Nat) by omega]
  exact ⟨(interior z _ _ (by decide) (by decide)).trans p,
    (interior z _ _ (by decide) (by decide)).trans q,
    (interior z _ _ (by decide) (by decide)).trans r,
    (interior z _ _ (by decide) (by decide)).trans t⟩

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
