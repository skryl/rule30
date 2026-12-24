import Rule30.CouplerStripeBridgeCrossing

/-! A history consists of actual first-strand results in their
temporal order. The sampling times differ from tap to tap, but
the map on phases is still triangular. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def history (s k : Nat) := List.ofFn fun i : Fin k => written s i.val
def record (y : Row) (k : Nat) := List.ofFn fun i : Fin k => result y i.val

theorem Track.record {y : Row} {n s : Nat} (h : Track y n s) {k : Nat}
    (l : k≤width n) : record y k=history s k := by
  apply congrArg (List.ofFn (n:=k))
  funext i
  exact (h.write (k:=i.val) (by omega)).new

@[simp] theorem length (s k : Nat) : (history s k).length=k := by simp [history]

theorem append (s k : Nat) : history s (k+1)=history s k++[written s k] := by
  apply List.ext_getElem
  · simp
  intro i l r
  by_cases p : i<k
  · rw [List.getElem_append_left (by simp [p])]
    simp only [history,List.getElem_ofFn]
  rw [length] at l
  have e : i=k := by omega
  subst i
  rw [List.getElem_append_right (by simp)]
  simp only [length,Nat.sub_self,List.getElem_cons_zero,history,List.length_ofFn,List.getElem_ofFn]

variable {s k i : Nat}

theorem toggled (h : Counter.ready k≤s) : written (s+2^k) k=(!written s k) := by
  unfold written RawCounter.target stamp
  rw [show s+2^k+tick k+1=s+tick k+1+2^k by omega]
  exact (Counter.clock k).flip _ (by change Counter.ready k≤_;omega)

theorem preserved (h : Counter.ready k≤s) (l : i<k) :
    written (s+2^k) i=written s i := by
  have q := Counter.increasing l
  unfold written RawCounter.target stamp
  rw [show s+2^k+tick i+1=s+tick i+1+2^k by omega]
  exact ((Counter.clock k).prior.later (t:=s+tick i+1)
    (show Counter.ready k≤_ by omega)) _ (by omega)

theorem lowFixed (h : Counter.ready k≤s) : history (s+2^k) k=history s k := by
  apply congrArg (List.ofFn (n:=k))
  funext i
  exact preserved h i.isLt

theorem historyCycle (h : Counter.ready k≤s) (q : Nat) :
    history (s+2^k*q) k=history s k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,lowFixed (Nat.le_trans h (Nat.le_add_right _ _)),ih]

end Rule30.WriteChain.Bridge
