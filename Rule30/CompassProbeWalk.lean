import Rule30.CompassProbeGate

/-!
A twenty-cell window moving left by ten sites every ten ticks.
The first departure from the repeated reference pattern locates
the gate. At that instant its controls and the selected record
still have their original values.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler

structure Lead (x : Row) (d : Nat) : Prop where
  mark : x (loc d)=(!rail (loc d))
  right : ∀ k, loc d<k → k<0 → x k=rail k

def wait (d : Nat) := 10*(d/20)
def target (x : Row) (d : Nat) := d+offset x (loc d)
def window (x : Row) (d : Nat) := frame x (wait d) (loc d)
def label (d : Nat) := rail (loc d)

theorem label.repeat (k r : Nat) : label (20*k+r)=label r := by
  rw [label,label,rail,rail,show loc (20*k+r)%5=loc r%5 by unfold loc;omega]

theorem window.at (x : Row) (k r : Nat) (hr : r<20) :
    window x (20*k+r)=run x (10*k) (-14-10*k-r) := by
  rw [window,wait,show (20*k+r)/20=k by omega,frame,
    show loc (20*k+r)+↑(10*k:Nat)= -14-10*k-r by unfold loc;omega]

theorem target.bounds (x : Row) (d : Nat) :
    d+2≤target x d ∧ target x d≤d+4 := by
  have a := offset.range x (loc d)
  unfold target
  omega

theorem loc.add (d k : Nat) : loc (d+k)=loc d-k := by unfold loc;omega

variable {x : Row} {d : Nat} {j : Int}

theorem Gate.next (h : Gate x j) : offset (frame x 5) j=offset x j := by
  have a := offset.range x j
  have same (k : Nat) (hk : k<offset x j) : frame x 5 (j-k)=x (j-k) := by
    rw [h.write k (by omega),decide_eq_false (by omega),Bool.xor_false]
  have z : frame x 5 j=x j := by simpa using same 0 (by omega)
  rw [offset,z,show frame x 5 (j-1)=x (j-1) from same 1 (by omega),offset]
  by_cases e : x j=x (j-1)
  · have b : 2<offset x j := by rw [offset,route,if_neg (by simp [e])];split <;> decide
    rw [show frame x 5 (j-2)=x (j-2) from same 2 b]
  simp only [route,if_pos e]

theorem Lead.guard (h : Lead x d) (m : Nat) (hm : 10*m≤d) :
    Gate (frame x (5*m)) (loc d) := by
  have p : frame x (5*m) (loc d)≠frame rail (5*m) (loc d) := by
    let y : Row := fun j => if j<0 then x j else rail j
    have r : Rightmost y rail (loc d) := by
      constructor
      · rw [show y (loc d)=x (loc d) by simp [y,loc];omega,h.mark]
        cases rail (loc d) <;> decide
      intro j hj
      unfold y
      split
      · exact h.right _ hj (by assumption)
      rfl
    have g : frame x (5*m) (loc d)=frame y (5*m) (loc d) := by
      exact cone (fun j _ hj => by unfold y;rw [if_pos (by unfold loc at hj;omega)])
    rw [g]
    exact (front r _).1
  rw [rail.period] at p
  refine ⟨(show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ p,?_⟩
  intro k hk hi
  calc
    frame x (5*m) k=frame rail (5*m) k :=
      cone (fun j a b => h.right j (by omega) (by unfold loc at hi;omega))
    _=rail k := by rw [rail.period]

theorem Lead.contact (h : Lead x d) : (∀ k<d, window x k=label k) ∧
    window x d=(!label d) := by
  constructor
  · intro k hk
    rw [window,wait,label,show 10*(k/20)=5*(2*(k/20)) by omega]
    calc
      frame x (5*(2*(k/20))) (loc k)=frame rail (5*(2*(k/20))) (loc k) :=
        cone (fun j a b => h.right j (by unfold loc at *;omega) (by unfold loc at b;omega))
      _=rail (loc k) := by rw [rail.period]
  rw [window,wait,show 10*(d/20)=5*(2*(d/20)) by omega]
  exact (h.guard _ (by omega)).mark

theorem Lead.local (h : Lead x d) (k : Nat) (hk : 20*k≤d) :
    let t := 10*k
    let j := loc d
    let y := frame x t
    Gate y j ∧ offset y j=offset x j ∧
    ∀ i≤offset x j, y (j-i)=x (j-i) := by
  have g : Gate (frame x (10*k)) (loc d) := by
    rw [show 10*k=5*(2*k) by omega]
    exact h.guard _ (by omega)
  dsimp only
  refine ⟨g,?_⟩
  clear g
  induction k with
  | zero => rw [Nat.mul_zero,origin];exact ⟨rfl,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have g : Gate (frame x (10*k)) (loc d) := by
      rw [show 10*k=5*(2*k) by omega]
      exact h.guard _ (by omega)
    have f : Gate (frame (frame x (10*k)) 5) (loc d) := by
      rw [← add,show 10*k+5=5*(2*k+1) by omega]
      exact h.guard _ (by omega)
    rw [show 10*(k+1)=10*k+5+5 by omega,add,add,f.next,g.next,a]
    refine ⟨rfl,?_⟩
    intro i hi
    rw [f.write _ (by rw [g.next,a];omega),g.write _ (by omega),g.next,b _ hi]
    exact (show ∀ a b : Bool, ((a ^^ b) ^^ b)=a by decide) _ _

theorem Lead.execute (h : Lead x d) :
    let t := wait d
    let j := loc d
    let s := loc (target x d)
    let y := frame x t
    offset y j=offset x j ∧
    (∀ i≤offset x j, y (j-i)=x (j-i)) ∧
    frame x t s=x s ∧ frame x (t+5) s=(!x s) ∧ frame x (t+10) s=x s := by
  obtain ⟨g,a,b⟩ := h.local (d/20) (by omega)
  have r : loc (target x d)=loc d-offset x (loc d) := loc.add ..
  dsimp only [wait]
  rw [r,add,add]
  refine ⟨a,b,b _ (by omega),?_,?_⟩
  · rw [g.write _ (by omega),a,b _ (by omega)]
    simp
  rw [← a,g.restore,a,b _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Probe
