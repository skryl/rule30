import Rule30.DoubleTapePentBeatLanguage

/-!
Sharpness at site −535, over all ordinary and marked literal streams.
Any rule using at most ten successive samples that ever triggers
also triggers within the first 25534 starts of a fixed negative input.
Exactly two longer words first separate a marked zero at width eleven.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
set_option Elab.async false

inductive Legal : Row → Prop
  | stream {p : Stream} (h : Binary p) (s : State) : Legal (Stream.input p s)
  | finite {p : Stream} (h : Binary p) (n : Nat) (s : State) : Legal (Flash.input p n s)

variable {x y : Row} {p : Stream} {s : State} {i t k : Nat} {next : Bool}

private theorem loaded (a : Control x) (h : Binary p) (g : Loaded p s y i next)
    (l : Stream.clock p i≤t) (u : t<Stream.clock p (i+1))
    (w : ∀ r,¬hears r y t) : found x (samples (trace y) t 11) := by
  obtain ⟨e,b,d⟩ := h i
  rw [Stream.clock,d,(lengths _ _).2.1] at u
  have z : samples (trace y) t 11 =
      samples (clock e b (Stream.state p s (i+1)) next) (t-Stream.clock p i) 11 := by
    funext j
    rw [samples,samples,←g.view d (by omega),←Nat.add_assoc,Nat.add_sub_of_le l]
  rw [z]
  apply a.slot (by omega)
  intro r f
  exact w r (fun j => (congrFun z j).trans (f j))

theorem Control.covers (a : Control x) (m : Legal y) (w : ∀ r,¬hears r y t) :
    found x (samples (trace y) t 11) := by
  cases m with
  | @stream p h s =>
    obtain ⟨i,l,u⟩ := Tempo.current p t
    exact loaded a h (h.ready s i) l u w
  | @finite p h n s =>
    obtain ⟨i,l,u⟩ := Tempo.current p t
    by_cases b : i<n
    · obtain ⟨_,g⟩ := h.finite s b
      exact loaded a h g l u w
    have d := Stream.later p n (i-n)
    rw [Nat.add_sub_of_le (by omega)] at d
    rw [show samples (trace (Flash.input p n s)) t 11 =
        samples (plain false) (period false+(t-Stream.clock p n)-delay false) 11 from ?_]
    · exact a.stock _ _
    funext j
    have := times false
    rw [samples,samples,trace,show t+j.val=Stream.clock p n+(t-Stream.clock p n+j.val) by omega,
      run_add,terminal (Flash.terminal p n s) false]
    exact congrArg (plain false) (by omega)

theorem Control.language (a : Control x) (z : ∀ r t,¬hears r x t) (m : Legal y) (t : Nat) :
    found x (samples (trace y) t 11) ↔ ∀ r,¬hears r y t := by
  refine ⟨?_,a.covers m⟩
  rintro ⟨u,_,g⟩ r h
  exact z r u (fun j => (congrFun g j).trans (h j))

theorem language (m : Legal y) (t : Nat) :
    found reference (samples (trace y) t 11) ↔ ∀ r,¬hears r y t :=
  reference_control.language negative m t

theorem Control.minimum (a : Control x) (m : Legal y) (t : Nat) (l : k≤10) :
    found x (samples (trace y) t k) := by
  by_cases w : ∃ r,hears r y t
  · obtain ⟨r,h⟩ := w
    exact (a.short (r:=r) (b:=trace y) (t:=t) h).shorter l
  exact (a.covers m (fun r h => w ⟨r,h⟩)).shorter (by omega)

theorem minimum (m : Legal y) (t : Nat) (l : k≤10) :
    found reference (samples (trace y) t k) := reference_control.minimum m t l

theorem false_alarm (D : (Fin k → Bool) → Prop) (l : k≤10) (m : Legal y)
    (h : D (samples (trace y) t k)) :
    (∃ u,u<25534 ∧ D (samples (trace reference) u k)) ∧
    (∃ u,u<25534 ∧ D (samples (trace endless) u k)) := by
  have copy (x : Row) (a : Control x) : ∃ u,u<25534 ∧ D (samples (trace x) u k) := by
    obtain ⟨u,z,f⟩ := a.minimum m t l
    exact ⟨u,z,f.symm ▸ h⟩
  exact ⟨copy _ reference_control,copy _ endless_control⟩

def yes := Flash.input (fun _ => loop true true) 1 0

theorem yes_legal : Legal yes :=
  .finite (p:=fun _ => loop true true) (fun _ => ⟨_,_,rfl⟩) 1 0

theorem yes_both (r : Bool) : hears r yes (1250+r.toNat) := by
  rw [yes,report (p:=fun _ => loop true true) (fun _ => ⟨_,_,rfl⟩)]
  exact ⟨0,by decide,rfl,rfl,by decide +kernel⟩

theorem distinct (r : Bool) : ¬found reference (samples (trace yes) (1250+r.toNat) 11) :=
  fun h => (language yes_legal _).mp h r (yes_both r)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
