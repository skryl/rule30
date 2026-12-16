import Rule30.WatchHeadCanalTwinNorDialFace

/-! A high on the Link sample is generated at the second or
third lap according to a. If b is low no such high ever arrives. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
open Rule30.CyclicScan
open Meter.Thirteen
set_option Elab.async false

def lap (a : Bool) := 2+a.toNat
def later (x : Row) (t : Nat) := run x (10+t)

variable {x : Row} {a : Bool} {p : Two.Data} {i : Nat}

theorem Panel.signal (h : Panel x p) (l : 10+Cycle.date i≤(path p).length) :
    later x (Cycle.date i) 2=decide (i=lap p.1) := by
  have lengths : ∀u v : Bool,(path (u,v)).length≤62 := by decide +kernel
  have w : i<4 := by
    have e : (path p).length≤62 := lengths p.1 p.2
    unfold Cycle.date at l;omega
  have c : ∀u v : Bool,∀k : Fin 4,10+Cycle.date k.val≤(path (u,v)).length →
      let d := stage (u,v) (10+Cycle.date k.val)
      1<d.width ∧ ∀r∈d.free,(d.val r).testBit 1=decide (k.val=lap u) := by decide +kernel
  obtain ⟨_,b,m,g⟩ := h.frame l
  obtain ⟨f,d⟩ := c p.1 p.2 ⟨i,w⟩ l
  exact (g 1 f).symm.trans (d _ m)

theorem Panel.locked (h : Panel x (a,false)) (l : 38≤i) :
    Locked (run x i) 0 (1+i) := by
  have g : Trip.quiet.holds x 0 := h.2
  have t := (Coupler.closed h.1 g Trip.quiet_checked).2
  rw [show Trip.quietPath.length=38 by decide +kernel] at t
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction r with
  | zero => exact t
  | succ i ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact ih.step.2

theorem Panel.off (h : Panel x (a,false)) : Link.Quiet (later x) := by
  have g : Trip.quiet.holds x 0 := h.2
  have f := (Coupler.closed h.1 g Trip.quiet_checked).1
  have q (j : Nat) : Lower (later x j) 0 (11+j) ∧ ¬hit (later x j) 0 := by
    rw [later,show 11+j=1+(10+j) by omega]
    refine ⟨?_,by simpa using f 0 (10+j)⟩
    by_cases e : 38≤10+j
    · exact (h.locked e).1
    exact (h.frame (by rw [show (path (a,false)).length=38 by rfl];omega)).1
  have v (j : Nat) : later x (Cycle.date j) 2=false := by
    by_cases e : 38≤10+Cycle.date j
    · obtain ⟨_,z,m,t⟩ := h.locked e
      have c : ∀r∈safe 6,r.testBit 1=false := by decide +kernel
      rw [show (1+(10+Cycle.date j))%13=6 by unfold Cycle.date;omega] at m
      exact (t 1 (by decide)).symm.trans (c _ m)
    rw [h.signal (by rw [show (path (a,false)).length=38 by rfl];omega)]
    simp only [decide_eq_false_iff_not]
    unfold Cycle.date at e;unfold lap;omega
  exact ⟨fun i => Link.live (fun j _ => q j) (v i),v,
    fun _ => Cycle.dormant (fun j _ => (q j).1 3)⟩

theorem Panel.on (h : Panel x (a,true)) : Link.Report (later x) (lap a) := by
  have e : check 1 (Trip.send (bits (a,true))) (path (a,true))=true := by
    cases a
    · exact Trip.early_checked
    exact Trip.late_checked
  have l : (path (a,true)).length=10+(Cycle.date (lap a)+5) := by cases a <;> rfl
  obtain ⟨s,g⟩ := verified h.1 h.2 e
  rw [l] at s g
  have v : Pulse (later x (Cycle.date (lap a)+5)) 0 :=
    ⟨s.2.phase (by unfold Cycle.date;omega),g⟩
  refine Link.report ?_ ⟨?_,?_⟩ ⟨v.1,v.now.2⟩ ?_
  · intro i u
    rw [later,show 11+i=1+(10+i) by omega]
    exact s.1 _ (by omega)
  · simpa using h.signal (i:=lap a) (by rw [l];omega)
  · intro i u
    change later x (Cycle.date i) 2≠true
    rw [h.signal (by rw [l];unfold Cycle.date;omega)]
    simp only [ne_eq,decide_eq_true_eq]
    omega
  intro i
  rw [later,later,←Nat.add_assoc,run_add]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
