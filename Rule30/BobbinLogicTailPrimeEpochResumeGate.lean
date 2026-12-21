import Rule30.BobbinLogicTailPrimeEpochResume

/-!
There are two independent inputs to the local gate law. The command
chooses a boundary trace. The bit already in the register is an operand,
including when its value differs from that command. On the unmodified
weighted trajectory the two inputs agree.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Resume
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

variable {x y s t : Tape} {n m i j : Nat} {b c d : Bool}

/-- On the low two quotient bits, command false chooses a signed
unit step and command true chooses a reflection. A change of four
accounts for the third digit in the same physical encoding. -/
def move (b c : Bool) (u : Fin 8) : Fin 8 :=
  (if b then (if c then 2 else 0)-u else u+(if c then 1 else 7))+
    (if u.val%4=(if c then 2 else 3) then 4 else 0)

def enable (c : Bool) (u : Fin 8) :=
  !c || (u.val.testBit 1 == u.val.testBit 2)

def code (c : Bool) (u : Fin 8) := fillTrace (front c).reverse (word u).testBit

private theorem table : ∀ b c u,
    let r := act b (code c u)
    decode r=value (move b c u) c ∧ test r 2=(!c) ∧
      (test r 3 || test r 2)=enable c u := by
  decide +kernel

theorem codeAt (e : Clear s) (i : Nat) (c : Bool) :
    Same 4 (stored i c s) (code c (phase i)) :=
  fillLocalMany (counter e i) _

/-- A literal register update, followed by two ticks shared by both
commands. The next gate can use the low digit directly as a raw cell. -/
theorem law (b : Bool) {u : Fin 8} (h : Same 4 x (code c u)) :
    let r := act b x
    decode r=value (move b c u) c ∧ test r 2=(!c) ∧
      (test r 3 || test r 2)=enable c u := by
  have g : Same 4 (act b x) (act b (code c u)) := fillLocalMany h _
  have l : Same 4 (test (act b x)) (test (act b (code c u))) := fillLocalMany g _
  dsimp only
  rw [decode_same g,l 2 (by decide),l 3 (by decide)]
  exact table b c u

/-- The fifth cell really changes at the next tick when enabled. Its
old value is not constrained. -/
theorem executeGate {u : Fin 8} (h : Future x n (finish b))
    (p : Same 4 (drop x n) (code c u)) :
    decode (drop (steps x 24) n)=value (move b c u) c ∧
    steps x 26 (n+2)=(!c) ∧
    steps x 27 (n+4)=(steps x 26 (n+4) ^^ enable c u) := by
  obtain ⟨r,t⟩ := execute h
  have g := law b p
  dsimp only at g
  rw [←r,←t] at g
  refine ⟨g.1,g.2.1,?_⟩
  change push (steps x 26) ((n+2)+2)=_
  rw [push,←g.2.2]
  rfl

theorem isolated (i : Nat) (s : Tape) (b : Bool) (j : Nat) :
    stored i (!b) s j=(stored i b s j ^^ decide (j=0)) := by
  cases b
  · exact change i s j
  · rw [Bool.not_true,change,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem changes (u : Fin 8) (b : Bool) :
    move b (!b) u≠move b b u ∧
    (enable (!b) u≠enable b u ↔ u.val.testBit 1≠u.val.testBit 2) := by
  decide +revert +kernel

theorem sameFill (a : Trace) :
    Same m (fillTrace a x) (fillTrace a y) ↔ Same m x y := by
  constructor
  · intro h
    have e := Zero.Cycle.undo h a
    rwa [Repeat.unpacked,Repeat.unpacked] at e
  intro h
  exact fillLocalMany h _

/-- Even when the boundary actions differ, the stored low digit can
be recovered before undoing the action. -/
theorem retainedAct (e : Clear s) (f : Clear t) (l : 4≤m) :
    Same m (act b (stored i b s)) (act c (stored j c t)) ↔
      Same m (stored i b s) (stored j c t) := by
  constructor
  · intro h
    have z := decode_same (fun r hr => h r (by omega))
    rw [(law b (codeAt e i b)).1,(law c (codeAt f j c)).1] at z
    have u : b=c := congrArg Prod.fst z
    subst c
    exact (sameFill _).mp h
  intro h
  obtain ⟨_,rfl⟩ := distinguishes e f (fun r hr => h r (by omega))
  exact (sameFill _).mpr h

theorem retainedTest (e : Clear s) (f : Clear t) (l : 4≤m) :
    Same m (test (act b (stored i b s))) (test (act c (stored j c t))) ↔
      Same m (stored i b s) (stored j c t) :=
  (sameFill _).trans (retainedAct e f l)

/-- One common physical precision for all input counts on both branches. -/
theorem hierarchy (k : Nat) :
    ∃m≤48*2^(k+4), 4≤m ∧ ∀i j b c,
      Same m (test (act b (stored i b empty))) (test (act c (stored j c empty))) ↔
        (2*i+b.toNat)%2^(k+5)=(2*j+c.toNat)%2^(k+5) := by
  obtain ⟨m,l,g,r⟩ := classes k
  exact ⟨m,l,g,fun i j b c =>
    (retainedTest (fun _ _ => rfl) (fun _ _ => rfl) g).trans (r i j b c)⟩

end Field.Pair.Prime.Epoch.Half.Memory.Resume
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
