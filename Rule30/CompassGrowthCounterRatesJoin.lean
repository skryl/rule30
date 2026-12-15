import Rule30.CompassGrowthCounterRatesJoint

/-!
No earlier instruction uses the bridge. Its sole live entry is
selected by the final physical write of the halving program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Joint
open Stop (detector)

theorem cleared (s : State) (h : s.pc=go .loop true → s.y=0) :
    (next s).pc=go .loop true → (next s).y=0 := by
  rw [next,Two.step]
  cases e : s.pc with
  | none => simp [machine,e,go]
  | some pair =>
    rcases pair with ⟨q,b⟩
    rw [e] at h
    cases q <;> cases b <;> simp [machine,debit,go,endAt] at * <;>
      split <;> simp_all
    all_goals split <;> simp

variable (x y : Nat) (b : Bool)

theorem clear (i : Nat) : (state x y b i).pc=go .loop true → (state x y b i).y=0 := by
  induction i with
  | zero => intro h;cases h
  | succ i ih =>
    rw [state,atTime,Stop.successor]
    exact cleared _ ih

theorem unused {i : Nat} (l : i<count x y) : (state x y b i).pc≠go .loop true := by
  intro e
  have a := clear x y b i e
  obtain ⟨u,f,r,w⟩ := physical x y b l
  let z := run (row x y b) i
  let j := site (count x y) i
  have g : flag (state x y b i)=true := by rw [flag,e,zero,a,e];rfl
  have d : label (next (state x y b i))=true := by rw [next,Two.step,e,a];rfl
  change localRule (z (j-1-1)) (z (j-1)) (z (j-1+1))=_ at w
  rw [show j-1-1=j-2 by omega,Int.sub_add_cancel,show z (j-2)=_ from u,show z (j-1)=_ from f,
    show z j=_ from r,g,d,label,e] at w
  cases w

theorem advanced {i : Nat} (l : i<count x y) :
    Two.step program (early (state x y b i))=early (state x y b (i+1)) := by
  rw [early_step _ (unused x y b l),state,atTime,Stop.successor]

theorem running {i : Nat} (l : i<count x y) :
    ¬Two.stopped program (early (state x y b i)) := by
  have f := (entire b x y).active l
  change (state x y b i).pc≠none at f
  rw [Two.stopped,early]
  cases e : (state x y b i).pc with
  | none => exact False.elim (f e)
  | some pair =>
    rcases pair with ⟨q,v⟩
    cases q <;> cases v <;> simp [program,rename,machine,debit]

def number := station (script x y)

theorem armed (g : answer x y b=true) :
    Beacon.Armed (run (row x y b) (count x y)) (number x y) := by
  have h := (placed (script x y) b).flow
  rw [loaded,computed,g] at h
  exact ⟨h.1.socket,h.2⟩

theorem continued (g : answer x y b=true) :
    Beacon.VisitAt (number x y) (Beacon.small 1) (run (row x y b) (count x y+5)) :=
  ⟨_,5,armed x y b g,rfl,run_add _ _ _⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Joint
