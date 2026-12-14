import Rule30.CompassPulseLayout
import Rule30.CompassSwitchPages

/-!
The finite encoder. At the decision, the receiver must contain the
same data for every choice of the test word. Compute its initial
contents by a finite inverse sweep on a reference without the pulse.
The actual initial row includes the pulse. The encoder has no test
for whether the input word is zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse.Job
open Ruler (frame)
open Four.Signed (East earlier)

variable (q : Job)

def target (b : Nat) : Row := fun j =>
  if q.w+2≤j then frame (panel q.a q.d) q.K j else
  if j≤q.r then q.read b j else false

def bias (b : Nat) := earlier (q.target b) q.K

def reference (b : Nat) : Row := fun j =>
  if q.low≤j then q.bias b j else q.launch b j

def install (b : Nat) : Row := fun j =>
  if q.d≤j then q.launch b j else q.reference b j

theorem panel_high : East (panel q.a q.d) := by
  have g := q.ordering
  exact fun j h => panel.outside (Or.inl (by omega))

theorem target_high (b : Nat) : East (q.target b) := by
  intro j h
  have g := q.ordering
  rw [target,if_pos (by omega)]
  exact q.panel_high.after _ j h

theorem unfold_bias (b : Nat) : frame (q.bias b) q.K=q.target b := by
  have h := earlier.after (q.target_high b) q.K 0
  rw [Nat.add_zero,earlier] at h
  exact h

theorem prepared (b : Nat) (j : Int) (hj : q.low≤j) :
    frame (q.reference b) q.K j=q.target b j := by
  have h : ∀ i≥q.low, q.reference b i=q.bias b i :=
    fun i hi => by rw [reference,if_pos hi]
  rw [Ruler.same h _ _ hj,q.unfold_bias]

theorem loaded (b : Nat) (j : Int) (hj : q.w+2≤j) :
    q.reference b j=panel q.a q.d j := by
  have a := q.ordering
  rw [reference,if_pos (by omega)]
  apply Switch.reverse (earlier.east (q.target_high b) q.K) q.panel_high q.K
    (r:=q.w+2) _ j hj
  intro i hi
  change frame (q.bias b) _ _=_
  rw [q.unfold_bias,target,if_pos hi]

theorem pulse (b : Nat) : q.install b q.d=true := by
  rw [install,if_pos (Int.le_refl _),q.source]

theorem before (b : Nat) (j : Int) (hj : j<q.d) : q.install b j=q.reference b j := by
  rw [install,if_neg (by omega)]

/-- Each data site has its literal input value. Its neighbor is
wired to the bit or to zero, with alternate wiring. -/
theorem raw (b i : Nat) (hi : i<q.a.length) :
    q.install b (q.d-2*↑(i+1:Nat))=bit q.a i ∧
    q.install b (q.d-2*↑(i+1:Nat)-1)=(bit q.a i && decide ((i+1)%2=0)) := by
  have g := q.reaches
  unfold K latency at g
  rw [q.before _ _ (by omega),q.before _ _ (by omega),q.loaded _ _ (by omega),
    q.loaded _ _ (by omega)]
  exact panel.raw ..

theorem bounded (b : Nat) (j : Int) (h : j<min q.low (-2*↑(q.time b+q.offset:Nat)) ∨ 0<j) :
    q.install b j=false := by
  have g := q.ordering
  rcases h with h|h
  · have t := (@Int.lt_min j _ _).1 h
    rw [q.before _ _ (by omega),reference,if_neg (by omega),q.finite _ _ (.inl t.2)]
  rw [install,if_pos (by omega),q.finite _ _ (.inr h)]

/-- Erase the pulse and all higher rays. Only a comparison for
the proof, never applied in the actual execution. -/
def cut (b : Nat) : Row := fun j => if j<q.d then q.launch b j else false

theorem cut_blank (b : Nat) (j : Int) (hj : q.r<j) : q.cut b j=false := by
  rw [cut]
  split
  · exact q.gap b j hj (by assumption)
  rfl

theorem cut_target (b : Nat) (z : zero q.a=true) :
    frame (q.cut b) q.K=q.target b := by
  funext j
  have span := q.span
  have endpt := q.reaches
  rw [target]
  split
  · rw [(dark (q.cut_blank b) _).2 j (by omega),
      (dark (x:=panel q.a q.d) (j:=j) (fun i _ => panel.blank z _ i) _).1,panel.blank z]
  split
  · rw [←q.sample]
    apply cone
    intro i _ hi
    rw [cut,if_pos (by omega)]
  exact (dark (q.cut_blank b) _).2 j (by omega)

/-- On a zero word, even the compensated receiver is exactly the
ordinary launch. This is a whole-row equality. -/
theorem active (b : Nat) (z : zero q.a=true) : q.install b=q.launch b := by
  have e : East (q.cut b) := fun j hj => q.cut_blank b j (by have := q.ordering;omega)
  have f : q.bias b=q.cut b := by
    funext j
    apply Switch.reverse (earlier.east (q.target_high b) q.K) e q.K
      (r:=j) _ j (Int.le_refl _)
    intro i _
    rw [q.cut_target b z]
    exact congrFun (q.unfold_bias b) i
  funext j
  rw [install,reference,f,cut]
  split
  · rfl
  rw [if_pos (show j<q.d by omega)]
  split <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Pulse.Job
