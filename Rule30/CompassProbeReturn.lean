import Rule30.CompassProbeLogic

/-!
Recurring use of a nonlinear result, including after a one-site
diagnostic. The first output phase need not equal the launch phase.
A recurring right boundary is sufficient.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler

def Closed (x : Row) := ∀ j≥ -13, frame x 32 j=x j
def period (d : Nat) := 32*2^(d+6)

variable {x : Row} {d : Nat}

theorem Ready.closed (h : Ready x) : Closed x :=
  fun j l => (h.reset j l).trans (h j l).symm

theorem Closed.after (h : Closed x) (t : Nat) : Closed (frame x t) := by
  intro j hj
  rw [← add,Nat.add_comm,add]
  exact same h _ _ hj

theorem Closed.flip (h : Closed x) (k : Nat) : Closed (Switch.flip x (loc k)) := by
  have g : ∀ j≥ -13, Switch.flip x (loc k) j=x j :=
    fun _ p => (switched x k).2 _ (by unfold loc;omega)
  exact fun j p => (same g 32 j p).trans ((h j p).trans (g j p).symm)

private theorem double {a : Int} {t : Nat} (h : ∀ j≥a, frame x t j=x j) :
    ∀ j≥a-1, frame x (t+t) j=x j := by
  intro j hj
  rw [add]
  by_cases p : frame x t j=x j
  · have g : ∀ k≥j, frame x t k=x k := by
      intro k hk
      by_cases b : k=j
      · rwa [b]
      exact h _ (by omega)
    exact (same g t _ (Int.le_refl _)).trans p
  have r : Rightmost (frame x t) x j := ⟨p,fun _ b => h _ (by omega)⟩
  exact (show ∀ b c d : Bool, b≠c → c≠d → b=d by decide) _ _ _ (front r t).1 p

theorem Closed.block (h : Closed x) (w : Nat) :
    ∀ j≥ -13-(w:Int), frame x (32*2^w) j=x j := by
  induction w with
  | zero => simpa using h
  | succ w ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two,
      show (-13:Int)-↑(w+1:Nat)= -13-(w:Int)-1 by omega]
    exact double ih

theorem Closed.returning (h : Closed x) (d k : Nat) :
    ∀ j≥loc (d+5), frame x (period d*k) j=x j := by
  have a : ∀ j≥loc (d+5), frame x (period d) j=x j := by
    intro j l
    exact h.block _ _ (by unfold loc at l;omega)
  induction k with
  | zero => rw [Nat.mul_zero,origin];exact fun _ _ => rfl
  | succ k ih =>
    intro j l
    rw [Nat.mul_succ,add]
    exact (same ih _ j l).trans (a _ l)

theorem Closed.operates (h : Closed x) (d k : Nat) :
    let t := period d*k
    frame x t (loc (d+3))=x (loc (d+3)) ∧
    frame x t (loc (d+4))=x (loc (d+4)) ∧
    frame x t (loc (d+5))=x (loc (d+5)) ∧
    frame x (t+1) (loc (d+5))=
      (x (loc (d+5)) ^^ (x (loc (d+3)) || x (loc (d+4)))) := by
  have q := h.returning d k
  have a := q (loc (d+3)) (by unfold loc;omega)
  have b := q (loc (d+4)) (by unfold loc;omega)
  have c := q (loc (d+5)) (by omega)
  exact ⟨a,b,c,by rw [add,consume,a,b,c]⟩

theorem Lead.repeated (a : Lead x d) (h : Ready x) (k : Nat) :
    let t := finish d+period d*k
    let z := frame x (finish d)
    frame x t (loc (d+3))=value x d ∧
    frame x t (loc (d+4))=z (loc (d+4)) ∧
    frame x t (loc (d+5))=z (loc (d+5)) ∧
    frame x (t+1) (loc (d+5))=
      (z (loc (d+5)) ^^ (value x d || z (loc (d+4)))) := by
  dsimp only
  rw [Nat.add_assoc,add,add,← a.logic]
  exact (h.closed.after _).operates _ _

theorem Lead.edited (a : Lead x d) (h : Ready x) (k : Nat) :
    let z := frame x (finish d)
    let y := Switch.flip z (loc (d+3))
    let t := period d*k
    frame y t (loc (d+3))=(!value x d) ∧
    frame y t (loc (d+4))=z (loc (d+4)) ∧
    frame y t (loc (d+5))=z (loc (d+5)) ∧
    frame y (t+1) (loc (d+5))=
      (z (loc (d+5)) ^^ ((!value x d) || z (loc (d+4)))) := by
  have q := ((h.closed.after (finish d)).flip (d+3)).operates d k
  let z := frame x (finish d)
  have b : Switch.flip z (loc (d+3)) (loc (d+3))=(!value x d) := by
    rw [Switch.flip,if_pos rfl,← a.logic]
  have keep (i : Nat) (hi : i≠d+3) : Switch.flip z (loc (d+3)) (loc i)=z (loc i) := by
    rw [Switch.flip,if_neg (by unfold loc;omega)]
  dsimp only at q
  unfold z at b keep
  rw [b,keep (d+4) (by omega),keep (d+5) (by omega)] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Probe
