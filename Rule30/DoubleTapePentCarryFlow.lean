import Rule30.DoubleTapePentDebitCausal
import Rule30.DoubleTapePentRewriteWatchRun

/-!
Exact lifespan of a borrow difference. On arbitrary streams of
fresh blocks the phases separate through the first nonzero block
and coalesce thereafter. The criterion applies at actual remote
writes and at all times for one stationary detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
open Two.Feedback
open Five.PairLatch (exact_borrow)
open Five.Tandem (subtract)
set_option Elab.async false

structure Flow where
  block : Nat → Chunk
  digit : Nat → Bool

namespace Flow
open Rewrite.Watch (Ready alarm tail)

def program (f : Flow) : Rewrite.Program := fun i => (f.block i).op (f.digit i)
def fits (f : Flow) (m : Nat) := ∀ i, 807+(f.block i).time≤1212*m
def label (f : Flow) (i : Nat) := Rewrite.state (tail f.program i)
def zero (f : Flow) (i : Nat) := value (f.block i).bits=0
def clear (f : Flow) (i n : Nat) := ∀ j<n, f.zero (i+j)
def opening (f : Flow) (m i n d : Nat) := d+Rewrite.Watch.clock m (tail f.program i) n
def contact (f : Flow) (m i n d : Nat) (x : Row) :=
  run x (f.opening m i n d+(Rewrite.Watch.wait m+(f.block (i+n)).delay))

def different (m : Nat) (x y : Row) := ¬((alarm m).fires x ↔ (alarm m).fires y)

variable {f : Flow} {i n d m : Nat} {x y : Row} {a b : Bool}

theorem valid (f : Flow) : Rewrite.Watch.valid f.program := by
  intro i b
  rw [program,Chunk.response]
  cases (f.block i).charge (!b) <;> decide

theorem fits.limit (h : f.fits m) : Rewrite.Watch.fits m f.program :=
  ⟨f.valid,fun i => by rw [program,Chunk.period];exact h i⟩

theorem step (f : Flow) (i n : Nat) (a : Bool) :
    f.label i a (n+1)=if value (f.block (i+n)).bits=0 then
      (f.digit (i+n) ^^ f.label i a n) else true := by
  rw [label,Rewrite.Watch.tick]
  change Rewrite.active (((f.block (i+n)).op (f.digit (i+n))).next (f.label i a n))=_
  rw [Chunk.active_next,Chunk.charge,exact_borrow]
  by_cases h : value (f.block (i+n)).bits=0
  · simp [enable,value] at *
    simp [h,label]
  simp [enable,value] at *
  simp [h,label]

theorem clear_next (f : Flow) (i n : Nat) :
    f.clear i (n+1) ↔ f.clear i n ∧ f.zero (i+n) := by
  constructor
  · exact fun h => ⟨fun j l => h j (by omega),h n (by omega)⟩
  rintro ⟨a,b⟩ j hj
  rcases Nat.eq_or_lt_of_le (show j≤n by omega) with rfl|h
  · exact b
  exact a _ h

theorem separate (f : Flow) (i n : Nat) :
    f.label i false n≠f.label i true n ↔ f.clear i n := by
  induction n with
  | zero =>
    have e : f.label i false 0=false := rfl
    have u : f.label i true 0=true := rfl
    simp [e,u,clear]
  | succ n ih =>
    rw [step,step,clear_next,zero]
    split
    · rename_i h
      rw [and_iff_left h]
      exact (by cases f.digit (i+n) <;> simp [ih])
    simp_all

theorem trace (r : Ready m f.program i (run x d) a) (n : Nat) :
    (f.block (i+n)).Trace (f.contact m i n d x) (Rewrite.Watch.tape m f.program (i+n+1))
      (enable (f.digit (i+n)) (f.label i a n)) := by
  obtain ⟨v,u⟩ := (r.later f.valid n).launch
  rw [contact,opening,run_add,run_add,run_add]
  exact Chunk.natural (d:=f.digit (i+n)) v u

theorem commands (r : Ready m f.program i (run x d) false)
    (s : Ready m f.program i (run y d) true) (n : Nat) :
    f.contact m i n d x (f.block (i+n)).site≠
      f.contact m i n d y (f.block (i+n)).site ↔ f.clear i n := by
  rw [(trace r n).bit,(trace s n).bit,←separate]
  cases f.digit (i+n) <;> simp [enable]

theorem data (r : Ready m f.program i (run x d) false)
    (s : Ready m f.program i (run y d) true) (n : Nat) :
    let u := f.block (i+n)
    u.source (f.contact m i n d x)=u.source (f.contact m i n d y) ∧
    (u.result (f.contact m i n d x)≠u.result (f.contact m i n d y) ↔
      u.bits≠[] ∧ f.clear i n) := by
  dsimp only
  rw [(trace r n).data,(trace s n).data,(trace r n).debit,(trace s n).debit,←separate]
  cases (f.block (i+n)).bits with
  | nil => simp [subtract]
  | cons c w =>
    cases c <;> cases f.digit (i+n) <;> cases f.label i false n <;>
      cases f.label i true n <;> simp [enable,subtract]

theorem alarms (r : Ready m f.program i (run x d) false)
    (s : Ready m f.program i (run y d) true) (n : Nat) :
    different m (run x (f.opening m i n d)) (run y (f.opening m i n d)) ↔ f.clear i n := by
  rw [different,opening,run_add,run_add,(r.later f.valid n).hit,(s.later f.valid n).hit,
    ←separate]
  change (¬(f.label i false n=false ↔ f.label i true n=false)) ↔ _
  cases f.label i false n <;> cases f.label i true n <;> decide

theorem exact (h : f.fits m) (r : Ready m f.program i (run x d) false)
    (s : Ready m f.program i (run y d) true) (le : d≤1212*m) (t : Nat) :
    different m (run x t) (run y t) ↔ ∃ n, t=f.opening m i n d ∧ f.clear i n := by
  constructor
  · intro a
    have e : ∃ n, t=f.opening m i n d := by
      by_cases c : ∃ n, t=f.opening m i n d
      · exact c
      exfalso
      apply a
      rw [Rewrite.Watch.resume h.limit r le t,Rewrite.Watch.resume h.limit s le t]
      exact iff_of_false (fun ⟨n,b,_⟩ => c ⟨n,b⟩) (fun ⟨n,b,_⟩ => c ⟨n,b⟩)
    obtain ⟨n,rfl⟩ := e
    exact ⟨n,rfl,(alarms r s n).mp a⟩
  rintro ⟨n,rfl,b⟩
  exact (alarms r s n).mpr b

end Flow
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
