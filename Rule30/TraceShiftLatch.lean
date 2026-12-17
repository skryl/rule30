import Rule30.TraceShiftResult

/-!
The two possible control rays both change at the first step after
contact. Restoring either generated bit to its preceding value
permanently complements that control ray and leaves every higher
data ray untouched.
-/
namespace Rule30.TraceShift.Edge
open Ruler (frame)
open Carrier (ray)
open Clock (Root)
open ClockPipeline (change)
open Counter (one tap)

variable {x : Row} {k i : Nat}

theorem handoff (k i : Nat) : after k i=before (k+1) i := by
  rw [after,before,written,read,show arrival k (tap i)+1=arrival (k+1) (tap i) by
    unfold arrival;omega]

theorem peak (h : Root x) (n : Nat) : ray x (n+1) 1=true := by
  rw [Carrier.advance,(h.after n).blank _ (by omega),show (1:Int)-1=0 by omega,
    (h.after n).high]
  simp [localRule]

theorem valley (h : Root x) (n : Nat) (p : 0<n) : ray x (n+1) 2=false := by
  rw [Carrier.advance,show (2:Int)-2=0 by omega,show (2:Int)-1=1 by omega,
    (h.after n).high]
  cases n with
  | zero => omega
  | succ n => rw [peak h];rfl

def control (k : Nat) (s : Int) := lane k+s-1

theorem initial (h : Root x) (l : 0<k) {s : Int} (u : s=0 ∨ s=1) :
    frame x k (control k s) ≠ frame x (k+1) (control k s) := by
  unfold control lane
  rw [coordinate,coordinate]
  rcases u with rfl|rfl
  · rw [(h.after k).blank _ (by omega),
      show -2*↑k+0-1+2*↑(k+1:Nat)=(1:Int) by omega,peak h]
    decide
  rw [show -2*↑k+1-1+2*↑k=(0:Int) by omega,(h.after k).high,
    show -2*↑k+1-1+2*↑(k+1:Nat)=(2:Int) by omega,valley h k l]
  decide

def repair (x : Row) (k : Nat) (s : Int) :=
  change (run x (k+1)) (control k s+↑(k+1:Nat))

theorem restored (h : Root x) (l : 0<k) {s : Int} (u : s=0 ∨ s=1) :
    let j := control k s+↑(k+1:Nat)
    repair x k s j=run x k (j-1) ∧
      ∀ z, repair x k s z≠run x (k+1) z ↔ z=j := by
  refine ⟨?_,fun z => ClockPipeline.isolated ..⟩
  dsimp only
  rw [repair,change,if_pos rfl,
    show control k s+↑(k+1:Nat)-1=control k s+↑k by omega]
  have e := initial h l u
  exact (show ∀ a b : Bool, a≠b → (!b)=a by decide) _ _ e

theorem carried (x : Row) (k : Nat) (s : Int) (t : Nat) (l : k+1≤t) :
    Rightmost (run (repair x k s) (t-(k+1))) (run x t) (control k s+↑t) := by
  have g : Rightmost (repair x k s) (run x (k+1)) (control k s+↑(k+1:Nat)) := by
    refine ⟨(ClockPipeline.isolated ..).mpr rfl,?_⟩
    intro z hz
    exact if_neg (by omega)
  have a := g.after (t-(k+1))
  rwa [←run_add,Nat.add_sub_of_le l,show control k s+↑(k+1:Nat)+↑(t-(k+1):Nat)=
    control k s+↑t by omega] at a

end Rule30.TraceShift.Edge
