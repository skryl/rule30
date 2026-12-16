import Rule30.DoubleRelayBobbinTrackLatchFinite
import Rule30.DoubleRelayBobbinTrackLatchCache
import Rule30.DoubleRelayBobbinTrackLatchTiming

/-! The same two-counter table, with X initially zero or one. Every
finite unary-time listener can be forced to agree on these inputs by
a common deletion pattern. The one-timestamp launch cache separates them
on that very same pattern. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open HiddenTile.Ivy.Fifo (Word)
open FiniteDriver Interval
set_option Elab.async false

def branch (i : Fin 2) : Two.Instr (Fin 2) := if i=0 then .decX 1 0 else .halt
def initialX (b : Bool) : Two.Config (Fin 2) := ⟨0,b.toNat,0⟩
def done (b : Bool) := Halts (Two.step branch) (Two.stopped branch) (initialX b)

theorem stops : done true := ⟨1,rfl⟩

theorem runs : ¬done false := by
  rintro ⟨n,h⟩
  have z : iterateSource (Two.step branch) (initialX false) n=initialX false := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  rw [z] at h
  change (Two.Instr.decX (1 : Fin 2) 0)=.halt at h
  contradiction

def script (b : Bool) := Script.word branch (initialX b)
def fixed (b : Bool) := Fixed.word branch (initialX b)

variable (m : Machine)

theorem impossible (P : Word) (v : Bool → Word) (launch : Bool) :
    ¬∀ (b : Bool) (r : Nat → Nat), Strict r →
      (fires m (reset (Clock.trace P (v b) launch) r) ↔ done b) := by
  intro q
  have h := constant_answer m (Clock.rising P (v true) launch) (Clock.rising P (v false) launch)
    0 (fun _ => 0) (fun r _ a _ => q true r a) (fun r _ a _ => q false r a)
  exact runs (h.mp stops)

theorem cache (P v : Word) (b : Bool) (h : Emitter P v (done b))
    {r : Nat → Nat} (q : Strict r) (n : Nat) :
    (∃i,n≤i ∧ Cache.hits (reset (Clock.trace P v true) r) i=true) ↔ done b := by
  have d : reset (Clock.trace P v true) r=received (table P) (Weave.input v) r 0 0 := by
    funext i
    simp [reset,Clock.trace,received]
  rw [d]
  exact Cache.detects h q 0 0 n

def Separates (f g : Nat → Nat) :=
  Same m f g ∧ (∀n,∃i,n≤i ∧ Cache.hits f i=true) ∧ (∀i,Cache.hits g i=false)

theorem separation (P : Word) (v : Bool → Word) (h : ∀b,Emitter P (v b) (done b))
    (n : Nat) (skip : Nat → Nat) :
    ∃r : Nat → Nat,n≤r 0 ∧ Strict r ∧ (∀i,r i+skip i<r (i+1)) ∧
      Separates m (reset (Clock.trace P (v true) true) r)
                  (reset (Clock.trace P (v false) true) r) := by
  obtain ⟨r,a,b,c,d⟩ := indistinguishable m (Clock.rising P (v true) true)
    (Clock.rising P (v false) true) n skip
  refine ⟨r,a,b,c,d,fun j => (cache _ _ _ (h true) b j).mpr stops,?_⟩
  intro i
  apply Bool.eq_false_iff.mpr
  intro e
  exact runs ((cache _ _ _ (h false) b i).mp ⟨i,Nat.le_refl _,e⟩)

theorem script_separation (n : Nat) (skip : Nat → Nat) :
    ∃r : Nat → Nat,n≤r 0 ∧ Strict r ∧ (∀i,r i+skip i<r (i+1)) ∧
      Separates m (reset (Clock.trace Script.P (script true) true) r)
                  (reset (Clock.trace Script.P (script false) true) r) :=
  separation m Script.P script (fun b => Script.correct branch (initialX b)) n skip

theorem fixed_separation (n : Nat) (skip : Nat → Nat) :
    ∃r : Nat → Nat,n≤r 0 ∧ Strict r ∧ (∀i,r i+skip i<r (i+1)) ∧
      Separates m (reset (Clock.trace Fixed.P (fixed true) true) r)
                  (reset (Clock.trace Fixed.P (fixed false) true) r) :=
  separation m Fixed.P fixed (fun b => Fixed.correct branch (initialX b)) n skip

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
