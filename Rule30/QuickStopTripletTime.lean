import Rule30.QuickStopTripletStep

/-! Read commands with 001 at sites −2 through 0. Site 3 detects empty plus 21 ticks. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet

def before (c : Cfg) (k : Nat) := ∀ j<k, ¬ CTS.halted (iterateSource CTS.next c j)
def ended (c : Cfg) (k : Nat) := before c k ∧ CTS.halted (iterateSource CTS.next c k)

variable {x : Row} {c : Cfg} {k t : Nat}

theorem Rel.visit (h : Rel c x) (a : before c k) :
    Rel (iterateSource CTS.next c k) (run x (11*k)) := by
  induction k generalizing c x with
  | zero => exact h
  | succ k ih =>
    have n := h.step (a 0 (by omega))
    rw [Nat.mul_succ,Nat.add_comm (11*k) 11,run_add]
    exact ih n (fun j l => a (j+1) (by omega))

theorem Rel.atCommand (h : Rel c x) (a : before c k) :
    tape (run x (11*k))=(iterateSource CTS.next c k).tape :=
  (h.visit a).read

theorem Rel.gate (h : Rel c x) (a : before c (t/11)) :
    mark (run x t) ↔ t%11=0 := by
  have j := (h.visit a).wait.marker (t:=t%11) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at j
  exact j

theorem Rel.early (h : Rel c x) (a : before c k) :
    ∀ j<k+1,trial x j=false :=
  fun _ l => (h.visit (fun i v => a i (by omega))).wait.2

theorem Rel.finish (h : Rel c x) (a : ended c k) : First (trial x) (k+1) := by
  have v := (h.visit a.1).stopped a.2
  refine ⟨?_,h.early a.1⟩
  rw [trial,Nat.mul_succ,run_add]
  exact v.2.2

theorem Rel.breakAt (h : Rel c x) (a : ended c k) :
    (∀ t<11*k+21,run x t 3=idle t) ∧
    (run x (11*k+21) 3=true ∧ idle (11*k+21)=false) ∧
    (∀ t,reports x t ↔ t=11*k+21) ∧
    (∀ t,11*k+21≤t → ∃ d,d<34 ∧ run x (t+d) 3≠run x (t+d+11) 3) := by
  have r := h.finish a
  obtain ⟨u,v,w⟩ := h.wait.1.loss r
  rw [show 11*k+21=11*(k+1)+10 by omega]
  exact ⟨w,⟨u,v⟩,fun _ => h.wait.1.word r,fun _ l => h.wait.1.irreversible r l⟩

theorem Rel.forever (h : Rel c x) (a : ¬ Halts CTS.next CTS.halted c) :
    (∀ t,run x t 3=idle t) ∧ ∀ t,¬ reports x t := by
  have m (n : Nat) : before c n := fun i _ e => a ⟨i,e⟩
  refine ⟨fun t => h.wait.1.through (h.early (m t)) (by omega),?_⟩
  intro t g
  obtain ⟨j,e,_⟩ := h.wait.1.exact_word.mp g
  exact Bool.false_ne_true ((h.early (m j) j (by omega)).symm.trans e.1)

theorem Rel.report (h : Rel c x) :
    (∃ t,reports x t) ↔ Halts CTS.next CTS.halted c := by
  constructor
  · rintro ⟨t,e⟩
    exact Classical.byContradiction (fun a => (h.forever a).2 t e)
  rintro ⟨n,e⟩
  let p (j : Nat) := decide ((iterateSource CTS.next c j).tape=[])
  obtain ⟨k,q⟩ := earliest (p:=p) ⟨n,decide_eq_true e⟩
  have g : ended c k :=
    ⟨fun j l r => Bool.false_ne_true ((q.2 _ l).symm.trans (decide_eq_true r)),
      of_decide_eq_true (p:=(iterateSource CTS.next c k).tape=[]) q.1⟩
  exact ⟨_,((h.breakAt g).2.2.1 _).mpr rfl⟩

end Rule30.Quick.Stop.Free.Port.Triplet
