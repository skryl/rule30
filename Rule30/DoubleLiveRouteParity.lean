import Rule30.DoubleLiveRouteParityPass

/-!
Two growth modes, a common raw operand and one fixed stationary word.
For every odd dyadic valuation, switching growth reverses the halt
decision. At the last odd pass the controller is a literal cell and
the same cell alone can reverse the physical decision.
-/
namespace Rule30.Two.Scale.Switch
open Double.Live

def load (mode : Bool) (v : List Bool) := board mode v.length (v.count true) 0
def encoder (mode : Bool) := encoding (load mode)
def start (mode : Bool) (n : Nat) := check mode 0 n n 0 false

variable {mode : Bool} {m n k d y : Nat} {z : Row}

theorem prepare (mode : Bool) (b : n≤m) :
    Ready mode m n ((encoder mode).row (Halve.input m n)) := by
  have a : load mode (Halve.input m n)=board mode m n 0 := by
    simp [load,Halve.input,List.count_replicate,show n+(m-n)=m by omega]
  rw [encoder,encoded,a]
  exact fits_seed _ _ _

theorem initial (a : Ready mode m n z) (b : n≤m) : Rel mode (start mode n) z := by
  have g : At mode m n 0 n n 0 z := ⟨a,b,Nat.zero_le _,by simp,by cases mode <;> simp [stage]⟩
  have e : Rel mode (start mode n) (run z (time mode m 0 0)) := .test g
  simpa only [time,scan,Halve.tick,Halve.point,Nat.mul_zero,Nat.add_zero,run] using e

theorem valid (mode : Bool) (b : n≤m) :
    (simulation mode).Rel (start mode n) ((encoder mode).row (Halve.input m n)) :=
  initial (prepare mode b) b

/-- Each actual swap on the source orbit installs precisely the bit
observed in the row. This bit also decides whether to take one or
three credits per pair on the next pass. -/
theorem reload (a : Ready mode m n z) (b : n≤m) (e : n=2^(k+1)*d) (l : 0<d) :
    let t := endTick 1 m n k
    let u := time mode m (k+1) 0
    let p := run z (t+58) 1
    let next := test 1 (k+1) (mode && p) p (rate 1 mode*mass mode k d) 0 false
    p=bit k (2*d) (mass mode k d) ∧ p=decide (d%2=0) ∧
    t+58<u ∧
    iterateSource (step (program mode)) (start mode n) (cost mode (k+1) d)=next ∧
    Rel mode next (run z u) := by
  have r : 2^(k+1)≤m := Nat.le_trans (Nat.le_mul_of_pos_right _ l)
    (Nat.le_trans (Nat.le_of_eq e.symm) b)
  have g := Nat.pow_pos (n:=k+1) (by decide : 0<2)
  have lim := (Nat.le_log2 (show m≠0 by omega)).mpr r
  have h := e
  rw [Nat.pow_succ,Nat.mul_assoc] at h
  have v : At mode m n k (2*d) 0 (Halve.used (mass mode k d) false) z :=
    ⟨a,b,by omega,h,by simp [Halve.used,mass];ac_rfl⟩
  have q := v.observed
  rw [v.closed] at q
  have c := (update k d (mass mode k d) mode rfl).2
  have w : mass mode (k+1) d=rate 1 mode*mass mode k d := by
    cases mode <;> simp [mass,stage,rate,Nat.pow_succ]
    ac_rfl
  have s : At mode m n (k+1) d (mass mode (k+1) d) 0 z :=
    ⟨a,b,lim,e,by rw [Nat.zero_add];rfl⟩
  dsimp only
  rw [q,c,← w]
  refine ⟨rfl,by simp [initialBit],?_,?_,?_⟩
  · have := Halve.before _ (fits 1 b) (show k<k+1 by omega) 0
    unfold endTick time scan Halve.tick at *
    rw [Nat.mul_zero]
    omega
  · rw [start,reached _ _ _ l e]
    simp [check,fast,bit,odd]
  have f : Rel mode (check mode (k+1) d (mass mode (k+1) d) 0 false)
      (run z (time mode m (k+1) 0)) := .test s
  simpa [check,fast,bit,odd] using f

theorem classification (mode : Bool) (n : Nat) :
    Halts (step (program mode)) (stopped (program mode)) (start mode n) ↔
      ∃ k, Val n k ∧ gate mode k (n/2^k)=true := by
  rw [(simulation mode).correct (valid mode (Nat.le_refl n))]
  have e := (prepare mode (Nat.le_refl n)).event (Nat.le_refl n)
  constructor
  · rintro ⟨t,g⟩
    obtain ⟨j,v,u,_⟩ := (e _).mp g
    exact ⟨j,v,u⟩
  rintro ⟨j,v,u⟩
  exact ⟨_,(e _).mpr ⟨j,v,u,rfl⟩⟩

theorem Ready.result (a : Ready mode m n z) (b : n≤m) (v : Val n k) (t : Nat) :
    Halve.alarm.fires (run z t) ↔ gate mode k (n/2^k)=true ∧ t=endTick 1 m n k+59 := by
  rw [a.event b]
  constructor
  · rintro ⟨i,g,h,e⟩
    rw [g.unique v] at h e
    exact ⟨h,e⟩
  exact fun ⟨g,e⟩ => ⟨k,v,g,e⟩

theorem opposite (u : Ready false m n z) {w : Row} (v : Ready true m n w)
    (b : n≤m) (g : Val n k) (o : k%2=1) :
    Halve.alarm.eventually z ↔ ¬Halve.alarm.eventually w := by
  simp only [Detector.eventually,u.result b g,v.result b g,gate,decide_eq_true o]
  cases decide (k=0) <;> cases decide (n/2^k/2%2=1) <;> simp

/-- The odd pass has paid y actual pairs. The controller now decides
the exit, at a physical time independently fixed by the common grid. -/
theorem terminal (a : Ready mode m n z) (b : n≤m) (v : Val n k) :
    ∃ d y, n=2^k*d ∧ 2*y+1=base 1^(stage mode k)*d ∧
      iterateSource (step (program mode)) (start mode n) (oddCost mode k d y)=
        check mode k d 0 y true ∧
      Rel mode (check mode k d 0 y true) (run z (endTick 1 m n k)) ∧
      Rel mode (step (program mode) (check mode k d 0 y true))
        (run z (endTick 1 m n k+59)) ∧
      run z (endTick 1 m n k+58) 1=bit k d y ∧
      ∀ t, Halve.alarm.fires (run z t) ↔ bit k d y=true ∧ t=endTick 1 m n k+59 := by
  obtain ⟨d,e,r⟩ := v.split
  have f := factor (stage mode k) d
  obtain ⟨y,h⟩ : ∃ y, 2*y+1=base 1^(stage mode k)*d :=
    ⟨base 1^(stage mode k)*d/2,by omega⟩
  have atEnd : At mode m n k d 0 (2*y+1) z := ⟨a,b,v.limit b,e,by omega⟩
  refine ⟨d,y,e,h,arrived e h,?_,?_,?_,?_⟩
  · rw [← atEnd.closed]
    exact .test atEnd
  · rw [← atEnd.closed]
    exact atEnd.exit
  · rw [← atEnd.closed]
    exact atEnd.physical
  intro t
  rw [a.result b v,atEnd.gate]

/-- A counterfactual write to the final controller bit. At arrival,
the ordinary zero exit has the selected label and unchanged registers.
The fixed word occurs exactly once on the accepting intervention and
never on the rejecting intervention. -/
theorem redirected (a : At mode m n k d 0 (2*y+1) z) (v : Bool) :
    let w := Route.write (run z (endTick 1 m n k+58)) v
    let q : Config Label := orient (Halve.side k)
      (.test (Halve.side k) (fast mode k d) (decide (y=0)) true v) 0 (rate 1 (fast mode k d)*y)
    Rel mode (step (program mode) q) (run w 1) ∧
    ∀ t, Halve.alarm.fires (run w t) ↔ t=1 ∧ v=true := by
  have g := a.row.steer a.fit (a.parity.mpr (by omega)) v
  dsimp only
  refine ⟨?_,g⟩
  cases v
  · have e : ∀ t, ¬Halve.alarm.fires (run (run (Route.write (run z
        (endTick 1 m n k+58)) false) 1) t) := by
      intro t
      rw [← run_add,g];simp
    cases Halve.side k <;> exact .reject (fun ⟨t,h⟩ => e t h)
  cases Halve.side k <;> exact .stop ((g 1).mpr ⟨rfl,rfl⟩)

theorem odd_power (a : Ready mode m (2^k) z) (b : 2^k≤m) (o : k%2=1) (t : Nat) :
    Halve.alarm.fires (run z t) ↔ mode=true ∧ t=endTick 1 m (2^k) k+59 := by
  have v : Val (2^k) k := by simpa using (val_mul k 1).mpr rfl
  rw [a.result b v,gate,Nat.div_self (Nat.pow_pos (by decide : 0<2)),
    decide_eq_false (show k≠0 by omega),decide_eq_true o]
  cases mode <;> rfl

end Rule30.Two.Scale.Switch
