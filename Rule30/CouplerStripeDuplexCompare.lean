import Rule30.CouplerStripeDuplexDelay

/-! The same two cells give two readings at contact. At four ticks
the first missing high is still missing exactly when lane two was
present. At six ticks only simultaneous arrivals retain it. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {i n r : Nat} {s : Bits}

private theorem west (h : Mark x i s.1 true) (t : Nat) :
    ∀j≤(2:Int)*↑i,run x t j=stripe j := by
  induction t with
  | zero => exact h.1
  | succ t ih => exact advance ih

theorem Ready.arm (h : Ready x i s) (l : s.2=true) :
    Mark (run x 4) i s.1 false := by
  have p := (pulse h.1).2.2.2.2 (by simp)
  rw [tail,h.2.1,h.2.2] at p
  rcases s with ⟨a,b⟩
  change b=true at l
  subst b
  cases a with
  | false => exact p.relay.2.2.2.2 rfl
  | true => exact (pulse p).2.2.2.2 rfl

private theorem restored (h : Ready x i s) (a : Active s) (e : s.2=false) :
    ∀t,run (run x 4) t (2*↑i+2)=true := by
  have f : delay s=4 := by
    rcases s with ⟨u,v⟩
    cases u <;> cases v <;> first | rfl | contradiction | exact False.elim (a rfl)
  have g := h.release.2
  rw [f] at g
  have q (t : Nat) : ∀j≤(2:Int)*↑(i+1:Nat),run (run x 4) t j=stripe j := by
    induction t with
    | zero =>
      intro j p
      by_cases b : j≤2*↑i
      · exact west (s:=s) h.1 4 j b
      rw [run]
      rcases show j=2*↑i+1 ∨ j=2*↑i+2 by omega with w|w
      · rw [w,low,g.1]
      rw [w,alternating.two,high,g.2]
    | succ t ih => exact advance ih
  intro t
  rw [q _ _ (by omega),alternating.two,high]

theorem Ready.transfer (h : Ready x i s) (a : Active s) :
    run x 4 (2*↑i+2)=(!s.2) ∧ run x 6 (2*↑i+2)=(!value s) ∧
    (value s=true → Mark (run x 6) i false false) := by
  cases p : s.2 with
  | false =>
    have b : value s=false := by simp [value,p]
    rw [b]
    exact ⟨restored h a p 0,restored h a p 2,fun g => False.elim (Bool.false_ne_true g)⟩
  | true =>
    have r := h.arm p
    have k := r.relay
    have q := k.2.2.1
    rw [k.1] at q
    have b : value s=s.1 := by simp [value,p]
    rw [b]
    exact ⟨r.2.2.1,q,k.2.2.2.2⟩

private theorem missing (h : Rim x r) (e : r=2*i+2+n) (p : Span x n) :
    x (2*↑i+2)≠true := by
  obtain ⟨j,u,f,g,l⟩ := p
  have z : u=r := by
    rcases Nat.lt_trichotomy u r with v|v|v
    · exact False.elim (h.1 (g.2 _ (by omega)))
    · exact v
    exact False.elim (g.1 (h.2 _ (by omega)))
  have d := f.2
  rw [show (↑j:Int)=2*↑i+2 by omega,alternating.two,high] at d
  exact d

theorem Ready.spacing (h : Ready x i s) (a : Active s) (g : Rim x r)
    (e : r=2*i+2+n) :
    Span x n ∧ (Span (run x 4) (n+4) ↔ s.2=true) ∧
      (Span (run x 6) (n+6) ↔ value s=true) := by
  have p := h.transfer a
  refine ⟨h.1.span g e,⟨?_,fun j => (h.arm j).span (g.future 4) (by omega)⟩,
    ⟨?_,fun j => (p.2.2 j).span (g.future 6) (by omega)⟩⟩
  · intro j
    have d := missing (i:=i) (g.future 4) (n:=n+4) (by omega) j
    rw [p.1] at d
    simpa using d
  intro j
  have d := missing (i:=i) (g.future 6) (n:=n+6) (by omega) j
  rw [p.2.1] at d
  simpa using d

end Rule30.WriteChain.Duplex
