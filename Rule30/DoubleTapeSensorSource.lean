import Rule30.DoubleTapeSensorEdit

/-! At entry the register receives the two-counter computation.
Later the live octet can retire it. The entire initial exterior
beyond the entry cone remains free, without changing the controller,
the arrival time, or the result at arrival. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
open Ruler Routing.Op Two.Feedback.Five
open Rule30.Plan.Packed (pack)
set_option Elab.async false

def mount (x : Row) (t : Nat) := FromRay.install x (-↑t) t material
def observed (x : Row) (t n : Nat) := pack (fun i => run x (t+period*n+91617) (31+i)) 8
def continuing (x : Row) (t n : Nat) := ∀ i<n, accept (observed x t i)=true

structure Report (x : Row) (t : Nat) (P : Prop) : Prop where
  ready : Ready (run x t)
  initial : run x t 0=true ↔ P
  quiet : ∀ q u, u<t → ¬(alarm q).fires (run x u)

variable {x y : Row} {P : Prop} {t : Nat} {q : Bool}

theorem mount.high (x : Row) (t u : Nat) (i : Int) (lo : -(t:Int)+u≤i) :
    run (mount x t) u i=run x u i :=
  light_cone (fun _ _ _ => FromRay.high _ _ _ _ _ (by omega))

theorem mount.low (x : Row) (t : Nat) : LeftEq (run (mount x t) t) material := by
  intro i hi
  rw [readFrame,mount,FromRay.low _ _ _ _ _ (by omega),show i-↑t- -↑t=i by omega]

theorem report (h : Beacon.Incoming x t q) (e : q=true ↔ P) : Report (mount x t) t P := by
  have a : Ready (run (mount x t) t) :=
    ⟨mount.low _ _,(mount.high _ _ _ _ (by omega)).trans h.1.2.2⟩
  have l := h.agree (FromRay.high _ _ _ _) (Beacon.padded a.input)
  refine ⟨a,?_,?_⟩
  · rw [mount.high _ _ _ _ (by omega),h.1.2.1,e]
  intro b u lt hit
  apply h.excludes l lt
  intro i _ _
  exact (alarm.hit.mp hit i (by omega) (by omega)).trans
    (Beacon.padded (reference.ready b).input i (by omega) (by omega))

theorem Report.upper (h : Report x t P) (eq : ∀ i : Int, i≤t+1 → y i=x i) :
    Report y t P := by
  have same (u : Nat) (le : u≤t) (i : Int) (hi : i≤1) :
      run y u i=run x u i := light_cone (fun _ _ _ => eq _ (by omega))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    exact (same t (by omega) i (by omega)).trans (h.ready.1 i hi)
  · exact (same t (by omega) _ (by decide)).trans h.ready.2
  · rw [same t (by omega) _ (by decide),h.initial]
  intro q u lt a
  apply h.quiet q _ lt
  exact alarm.hit.mpr (fun i lo hi =>
    (same _ (Nat.le_of_lt lt) i hi).symm.trans (alarm.hit.mp a i lo hi))

theorem Report.repeats (h : Report x t P) : Pulse.eventuallyRepeats x := by
  have a := h.ready
  have b := a.next.1
  rw [←run_add] at b
  apply Pulse.half_period (t+period) t period (-↑(t+period:Nat)) (by decide)
  intro j lo
  rw [frame,frame,show j+↑period+↑t=j+↑(t+period:Nat) by omega]
  exact (b.1 _ (by omega)).trans (a.1 _ (by omega)).symm

theorem observed.eq (x : Row) (t n : Nat) : observed x t n=sample (run x t) n := by
  unfold observed sample
  apply congrArg (fun f => pack f 8)
  funext i
  rw [Nat.add_assoc,run_add]

theorem Report.active (h : Report x t P) (n : Nat) :
    Active (run x t) n ↔ P ∧ continuing x t n := by
  rw [h.ready.byteActive,h.initial]
  simp only [continuing,observed.eq]

theorem Report.rises (h : Report x t P) (u : Nat) :
    (alarm true).fires (run x u) ↔ ∃ n, u=t+period*n ∧ P ∧ continuing x t n := by
  by_cases lo : t≤u
  · have e := h.ready.rises (u-t)
    rw [←run_add,Nat.add_sub_of_le lo] at e
    rw [e]
    exact exists_congr fun n => by rw [h.active];exact and_congr (by omega) Iff.rfl
  exact iff_of_false (h.quiet _ _ (by omega)) (by rintro ⟨n,v,_⟩;omega)

theorem Report.falls (h : Report x t P) (u : Nat) :
    (alarm false).fires (run x u) ↔ ∃ n, u=t+period*n ∧ ¬(P ∧ continuing x t n) := by
  by_cases lo : t≤u
  · have e := h.ready.falls (u-t)
    rw [←run_add,Nat.add_sub_of_le lo] at e
    rw [e]
    exact exists_congr fun n => by rw [h.active];exact and_congr (by omega) Iff.rfl
  exact iff_of_false (h.quiet _ _ (by omega)) (by rintro ⟨n,v,_⟩;omega)

theorem Report.accepts (h : Report x t P) : (alarm true).eventually x ↔ P := by
  constructor
  · rintro ⟨u,f⟩
    obtain ⟨_,_,p,_⟩ := (h.rises u).mp f
    exact p
  intro p
  exact ⟨t,(h.ready.atZero _).mpr (h.initial.mpr p)⟩

theorem Report.halts (h : Report x t P) :
    (alarm false).eventually x ↔ ¬P ∨ ∃ i, accept (observed x t i)=false := by
  constructor
  · rintro ⟨u,f⟩
    obtain ⟨n,_,g⟩ := (h.falls u).mp f
    by_cases p : P
    · right
      exact Classical.byContradiction fun b => g ⟨p,fun i _ => by
        cases q : accept (observed x t i)
        · exact False.elim (b ⟨i,q⟩)
        rfl⟩
    exact Or.inl p
  rintro (a|⟨n,q⟩)
  · exact ⟨_,(h.falls _).mpr ⟨0,rfl,fun g => a g.1⟩⟩
  exact ⟨_,(h.falls _).mpr ⟨n+1,rfl,fun g => Bool.false_ne_true
    (q.symm.trans (g.2 n (by omega)))⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
