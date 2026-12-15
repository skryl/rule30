import Rule30.CompassBellShoreTrace

/-!
The transmission proof can start at the actual launch. Only the
blank-of-defects portion of that row used by the two receivers is
needed. There is no condition on earlier rows or the next cell.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Shore
open Carrier (ray)
open Ruler (frame)

def travel (s : Nat) := age s+226

/-- At departure, the interval runs up to but excludes the data site. -/
def Route (x : Row) (s : Nat) :=
  ∀ i : Int, 2-↑(travel s)≤i → i<↑(age s)+228 → run x (age s) i=run wall (age s) i

variable {x : Row} {s k : Nat}

theorem Ready.route (h : Ready x s) : Route x s := by
  intro i _ hi
  exact light_cone fun j _ e => h j (by unfold port;omega)

theorem Route.before (r : Route x s) (lo : k<travel s) :
    run x (age s+k) 2=run wall (age s+k) 2 := by
  rw [run_add,run_add]
  exact light_cone fun i l u => r i (by omega) (by unfold travel at lo;omega)

theorem Route.clear (r : Route x s) (lo : k<travel s) {i : Int}
    (a : ↑(port s)-2≤i) (b : i<↑(port s)) :
    ray x (age s+k) i=ray wall (age s+k) i := by
  rw [ray,ray,run_add,run_add]
  unfold travel at lo
  unfold port at a b
  exact light_cone fun j l u => r j (by unfold travel;omega) (by omega)

theorem Route.tick (r : Route x s) (lo : k<travel s) :
    line x s (age s+(k+1))=localRule (ray wall (age s+k) (↑(port s)-2))
      (ray wall (age s+k) (↑(port s)-1)) (line x s (age s+k)) := by
  rw [←Nat.add_assoc,line,Carrier.advance,r.clear lo (by omega) (by omega),
    r.clear lo (by omega) (by omega)]
  rfl

private theorem channel (s : Nat) : Route wall s := fun _ _ _ => rfl

theorem Route.carry (r : Route x s) (a : 13 ∣ s) (bound : k≤travel s) :
    (line x s (age s+k) ^^ line wall s (age s+k))=frame x (age s) 228 := by
  induction k with
  | zero =>
    rw [Nat.add_zero,line,line,west,
      repeat_at (i:=↑(port s)+104*↑(age s)) (j:=port s) (by unfold age;omega),
      low a,Bool.xor_false,ray,frame]
    congr 1
    unfold port
    omega
  | succ k ih =>
    have h : ∀ u v w : Bool,
        (localRule u false v ^^ localRule u false w)=(v ^^ w) := by decide
    rw [r.tick bound,(channel s).tick bound,quiet a,h,ih (by omega)]

theorem Route.drop (r : Route x s) (h : legal s) (a : ¬13 ∣ s)
    (lo : 2≤k) (hi : k≤travel s) :
    line x s (age s+k)=line wall s (age s+k) := by
  have b : ∀ j, ray wall (age s+j) (↑(port s)-1)=ray wall j (↑(port s)-1) := by
    intro j
    rw [west,west]
    exact repeat_at (by unfold age;omega)
  have e : line x s (age s+2)=line wall s (age s+2) := by
    rw [r.tick (by omega),(channel s).tick (by omega),b]
    rcases erased h a with u|u
    · rw [r.tick (by omega),(channel s).tick (by omega),b,u,
        localRule,localRule,localRule,localRule]
      simp
    rw [u,localRule,localRule]
    simp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction m with
  | zero => exact e
  | succ m ih =>
    rw [show 2+(m+1)=2+m+1 by omega,r.tick (by omega),
      (channel s).tick (by omega),ih (by omega) (by omega)]

theorem Route.output (r : Route x s) (h : legal s) :
    run x (due s) 2=(decide (13 ∣ s) && !frame x (age s) 228) := by
  have d : age s+travel s=due s := by unfold travel due;omega
  have endSite : line x s (age s+travel s)=run x (due s) 2 := by
    rw [line,d,ray,show (↑(port s):Int)-↑(due s)=2 by unfold port due;omega]
  have ref : line wall s (age s+travel s)=decide (13 ∣ s) :=
    reference h (by unfold travel age;omega)
  rw [←endSite]
  by_cases a : 13 ∣ s
  · have q := r.carry a (Nat.le_refl _)
    rw [ref,decide_eq_true a] at q
    rw [decide_eq_true a,←q]
    cases line x s (age s+travel s) <;> rfl
  rw [r.drop h a (by unfold travel;omega) (Nat.le_refl _),ref,decide_eq_false a,Bool.false_and]

/-- The launch wire is a physical sample of the running board. -/
theorem Route.receipt (r : Route x s) (h : legal s) :
    Heard x (due s) ↔ 13 ∣ s ∧ frame x (age s) 228=true := by
  have earlier (j : Nat) (p : 0<j) (l : j≤7) : run x (due s-j) 2=run wall (due s-j) 2 := by
    rw [show due s-j=age s+(travel s-j) by unfold travel due;omega]
    exact r.before (by unfold travel;omega)
  exact readout h earlier (r.output h)

theorem Entry.local_signal (a : Entry) (r : Route x a.stamp) :
    Heard x a.receipt ↔ a.hot ∧ frame x (age a.stamp) 228=true := by
  rw [Entry.receipt,r.receipt a.allowed,a.active]

end Rule30.Rotor.Front.Pair.Compass.Bell.Shore
