import Rule30.TrackSpoolDuoTwinRun

/-! Two two-counter tests with two physical bits. The first bit
tracks the original marker parity. The second bit counts retained
markers of a decrement. Thus a test of the same register can use
the updated value, even when both instructions decrement it. -/
namespace Rule30.TrackSpool.Duo.Twins.Pair
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 500000

def firstGate (d keep : Bool) (a : Twin.Token) : Action :=
  ⟨Twin.hit d a,fun b => keep && Twin.hit d a && !b⟩
def lastGate (d : Bool) (same : Bool → Bool) (a : Twin.Token) : Action :=
  ⟨false,fun b => !same b && Twin.hit (!d) a⟩
def flip (down : Bool) (same : Bool → Bool) : Action :=
  ⟨false,fun b => b && down && (same false ^^ same true)⟩

def front (d keep : Bool) (u : Twin.Bank) := u.map (firstGate d keep)
def back (d : Bool) (same : Bool → Bool) (u : Twin.Bank) := u.map (lastGate d same)
def script (d down : Bool) (same : Bool → Bool) (u v : Twin.Bank) :=
  front d (down && same false) u ++ (flip down same :: back d same v)

theorem oddCons (d : Bool) (a : Twin.Token) (u : Twin.Bank) :
    Twin.odd (Twin.size d (a::u))=(Twin.hit d a ^^ Twin.odd (Twin.size d u)) := by
  rw [Twin.size_cons]
  cases z : Twin.hit d a
  · simp
  rw [Bool.true_xor,Twin.odd,Twin.odd]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem retained (d b : Bool) (a : Twin.Token) :
    Twin.hit d (Twin.sift d (b ^^ Twin.hit d a) a)=(Twin.hit d a && !b) := by
  cases a with
  | none => simp [Twin.hit,Twin.sift]
  | some v => cases b <;> cases d <;> cases v <;> decide +kernel

theorem sifted (d keep : Bool) (u : Twin.Bank) (b h : Bool) :
    Bank.scan ⟨b,h⟩ (front d keep u)=
      ⟨Twin.finishBit d b u,h ^^ (keep && Twin.odd (Twin.size d (Twin.halve d b u)))⟩ := by
  induction u generalizing b h with
  | nil => simp [Bank.scan,front,Twin.halve,Twin.finishBit,Twin.odd,Twin.size]
  | cons a u ih =>
    rw [front,List.map_cons,←front,Bank.scan,advance,firstGate,Twin.halve,Twin.finishBit]
    dsimp only
    rw [ih,oddCons,retained]
    cases keep <;> cases b <;> cases Twin.hit d a <;> simp

theorem switched (d : Bool) (same : Bool → Bool) (u : Twin.Bank) (b h : Bool) :
    Bank.scan ⟨b,h⟩ (back d same u)=
      ⟨b,h ^^ (!same b && Twin.odd (Twin.size (!d) u))⟩ := by
  induction u generalizing h with
  | nil => simp [Bank.scan,back,Twin.odd,Twin.size]
  | cons a u ih =>
    rw [back,List.map_cons,←back,Bank.scan,advance,lastGate]
    simp only [Bool.xor_false,ih,oddCons]
    cases same b <;> simp [Bool.xor_assoc]

theorem firstValue {n : Nat} {s : Two.Config (Fin n)} {u : Twin.Bank} (a : Twin.Fit s u)
    (d keep : Bool) :
    Bank.scan Bank.zero (front d keep u)=
      ⟨decide (Twin.value s d=0),keep && decide (Twin.value s d-1=0)⟩ := by
  rw [Bank.zero,sifted,Twin.parity,Twin.tested a,Twin.size_halve,a d,if_pos rfl]
  simp only [Bool.false_xor,Bool.false_eq_true,↓reduceIte,Twin.firstPower,Twin.parityPower]

theorem adjust (down : Bool) (same : Bool → Bool) (k : Nat) :
    let b := decide (k=0)
    let high := down && same false && decide (k-1=0)
    advance (flip down same) ⟨b,high⟩=⟨b,down && same b && decide (k-1=0)⟩ := by
  cases k
  · cases down <;> cases h : same false <;> cases j : same true <;> simp [advance,flip,h,j]
  simp [advance,flip]

theorem pair {n : Nat} {s : Two.Config (Fin n)} {u v : Twin.Bank}
    (a : Twin.Fit s u) (e : Twin.Fit s v) (d down : Bool) (same : Bool → Bool) :
    let k := Twin.value s d
    let b := decide (k=0)
    Bank.scan Bank.zero (script d down same u v)=
      ⟨b,if same b then down && decide (k-1=0) else decide (Twin.value s (!d)=0)⟩ := by
  dsimp only
  rw [script,Bank.join,firstValue a,Bank.scan,adjust,switched,Twin.tested e]
  cases same (decide (Twin.value s d=0)) <;> simp

end Rule30.TrackSpool.Duo.Twins.Pair
