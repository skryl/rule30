import Rule30.TransitGaugeLine
import Rule30.Locality

/-!
The earlier NAND result is actually consumed. Arbitrarily replace
every bit from that result eastward on a diagnostic copy. On the
later gate the only bit of this replacement that can matter is the
earlier result. It matters exactly when the later comparison is true.
-/
namespace Rule30.Transit.Gauge

variable {x y : Row} {m n d : Nat}

private theorem ridge (h : Holds x m (n+1)) :
    step x (2+↑n)=true := by
  rw [step,h.right _ (by omega) (by omega),decide_eq_false (by omega),
    h.right _ (by omega) (by omega),decide_eq_true (by omega)]
  rfl

private theorem profile (h : Holds x m (n+2)) (p : 0<m) :
    run x 2 (2+↑n)=true ∧ run x 2 (3+↑n)=false := by
  have a : Holds (step x) (m-1) (n+1) := h.next (by omega)
  have s := ridge a
  have t := ridge h
  rw [show (2:Int)+↑(n+1:Nat)=3+↑n by omega] at t
  refine ⟨s,?_⟩
  change step (step x) (3+↑n)=false
  rw [step,show (3:Int)+↑n-1=2+↑n by omega,a.right _ (by omega) (by omega),
    decide_eq_true (by omega),t,localRule,Bool.true_or]
  rfl

/-- Everything strictly west of the earlier result is retained.
The eastern continuation can be entirely different. -/
def Copy (x y : Row) (n d : Nat) :=
  ∀ j<site d, y j=run x (time n d) j

theorem Copy.relay (h : Holds x (4*m) (4*n)) (e : Copy x y n d)
    (a : n≤m) (p : 0<d) (f : d≤n) :
    run y (4*d-1) 2=(!y (site d)) := by
  let t := time n d
  let r := 4*d-3
  have b : 2≤t ∧ t+r=4*n ∧ r+3=4*d := by unfold t r time;omega
  have start : Holds (run x t) (4*m-t) r := by
    rw [show r=4*n-t by omega]
    exact h.before t (by omega) (by omega)
  have before := h.before (t-2) (by omega) (by omega)
  rw [show 4*n-(t-2)=r+2 by omega] at before
  have v := profile before (by omega)
  rw [←run_add,Nat.sub_add_cancel b.1] at v
  have setup : Holds y (4*m-t) r := by
    refine ⟨?_,?_⟩
    · exact fun j hj => (e j (by unfold site;omega)).trans (start.left _ hj)
    exact fun j hj u => (e j (by unfold site;omega)).trans (start.right _ hj u)
  have read : select y r=y (site d) := by
    rw [select,e _ (by unfold site;omega),e _ (by unfold site;omega),
      show (4:Int)+↑r=site d by unfold site;omega]
    change (run x t (2+↑r) && (run x t (3+↑r) || y (site d)))=_
    rw [v.1,v.2,Bool.false_or,Bool.true_and]
  rw [show 4*d-1=r+2 by omega,setup.transmit (by omega),read,
    decide_eq_true (show r%2=1 by omega),Bool.xor_true]

/-- The earlier value is relayed unchanged through every open gate.
A closed gate instead writes one for every possible incoming value. -/
theorem Copy.output (h : Holds x (4*m) (4*n)) (e : Copy x y n d)
    (p : 0<d) (f : d≤n) :
    run y (4*d) 1=(!(decide (n<m) && !y (site d))) := by
  have keep (j : Int) (hj : j≤1) :
      run y (4*d-1) j=run x (4*n+2) j := by
    rw [show 4*n+2=time n d+(4*d-1) by unfold time;omega,run_add]
    exact light_cone (fun i _ hi => e i (by unfold site;omega))
  obtain ⟨a,b⟩ := pair h
  rw [show 4*d=4*d-1+1 by omega,run,step,show (1:Int)-1=0 by decide,
    show (1:Int)+1=2 by decide,keep _ (by decide),keep _ (by decide),a,b]
  by_cases active : n<m
  · rw [e.relay h (by omega) p f]
    simp [localRule,active,show ¬m≤n by omega]
  simp [localRule,active,show m≤n by omega]

theorem chain (h : Holds x (4*m) (4*n)) (p : 0<d) (f : d≤n) :
    run x (4*n+3) 1=(!(decide (n<m) && !run x (time n d) (site d))) := by
  have e : Copy x (run x (time n d)) n d := fun _ _ => rfl
  have a := e.output h p f
  rwa [←run_add,show time n d+4*d=4*n+3 by unfold time;omega] at a

/-- A change at any station reaches every later open station.
The same diagnostic copy may be used at all the receiving sites. -/
theorem Copy.arrive (h : Holds x (4*m) (4*n)) (e : Copy x y n d)
    {i : Nat} (p : i<d) (f : d≤n) :
    run y (4*(d-i)) (site i)=(!(decide (n<m+2*i) && !y (site d))) := by
  have base := h.offset (show i≤n by omega)
  have c : Copy (offset x i) (offset y i) (n-i) (d-i) := by
    intro j hj
    rw [run_offset,offset,show time (n-i) (d-i)=time n d by unfold time;omega]
    exact e _ (by unfold site at *;omega)
  have a := c.output base (by omega) (by omega)
  rw [run_offset,offset,show site (d-i)+4*↑i=site d by unfold site;omega,
    show decide (n-i<m+i)=decide (n<m+2*i) from decide_eq_decide.mpr (by omega)] at a
  exact a

theorem linked (h : Holds x (4*m) (4*n)) {i : Nat} (p : i<d) (f : d≤n) :
    run x (time n i) (site i)=
      (!(decide (n<m+2*i) && !run x (time n d) (site d))) := by
  have e : Copy x (run x (time n d)) n d := fun _ _ => rfl
  have a := e.arrive h p f
  rwa [←run_add,show time n d+4*(d-i)=time n i by unfold time;omega] at a

end Rule30.Transit.Gauge
