import Rule30.DoubleTapePentBeatPass

/-! Arbitrary finite and infinite trains of ordinary and marked literals.
An alarm is possible only when a marked literal has returned state zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
set_option Elab.async false

def Binary (p : Stream) := ∀ i,∃ e b,p i=loop e b

def Loaded (p : Stream) (s : State) (x : Row) (i : Nat) (next : Bool) :=
  let u := run x (Stream.clock p i)
  Mode u (Stream.state p s i) ∧ ∃ y,Down u ((p i).make y) ∧ Continues y next

def Hit (p : Stream) (s : State) (r : Bool) (t i : Nat) :=
  (p i).device.cost=10 ∧ t=Stream.clock p i+1250+r.toNat ∧ Stream.state p s (i+1)=0

variable {p : Stream} {s : State} {x : Row} {n i t : Nat} {next : Bool}

theorem Binary.mixed (h : Binary p) : Tempo.Mixed p := by
  intro j
  obtain ⟨e,b,a⟩ := h j
  rw [a,(lengths _ _).1]
  unfold Tempo.Allowed
  cases e <;> decide

theorem Binary.ready (h : Binary p) (s : State) (i : Nat) :
    Loaded p s (Stream.input p s) i true := by
  have a := (Stream.execute p s i).1
  obtain ⟨e,b,g⟩ := h (i+1)
  exact ⟨a.2,_,a.prepared,e,b,_,g ▸ Stream.supply p (i+1)⟩

theorem Binary.finite (h : Binary p) (s : State) (l : i<n) :
    ∃ next,Loaded p s (Flash.input p n s) i next := by
  have a := Flash.prepared p n s (Nat.le_of_lt l)
  by_cases b : i+1<n
  · obtain ⟨e,d,g⟩ := h (i+1)
    refine ⟨true,a.2,_,a.current l,e,d,Flash.floor p n (i+2),?_⟩
    rw [Flash.floor,show n-(i+1)=n-(i+2)+1 by omega,Flash.load,g]
    exact fun _ _ => rfl
  refine ⟨false,a.2,_,a.current l,?_⟩
  change Flash.floor p n (i+1)=Flash.tail
  rw [Flash.floor,show n-(i+1)=0 by omega,Flash.load]

theorem Loaded.view (a : Loaded p s x i next) {e b : Bool} (g : p i=loop e b)
    (l : t<period e+10) :
    trace x (Stream.clock p i+t)=clock e b (Stream.state p s (i+1)) next t := by
  obtain ⟨m,y,w,c⟩ := a
  rw [g] at w
  rw [trace,run_add,Stream.state,g]
  exact Beat.view w m c l

theorem Loaded.read (a : Loaded p s x i next) (h : Binary p) (r : Bool)
    (lo : Stream.clock p i≤t) (hi : t<Stream.clock p (i+1)) :
    hears r x t ↔ Hit p s r t i := by
  obtain ⟨e,b,g⟩ := h i
  obtain ⟨m,y,w,c⟩ := a
  rw [g] at w
  rw [Stream.clock,g,(lengths _ _).2.1] at hi
  have d := hear w m c r (show t-Stream.clock p i<period e by omega)
  rw [hears_add,Nat.add_sub_of_le lo] at d
  rw [d,Hit,Stream.state,g,(lengths _ _).1]
  have : size e=10 ↔ e=true := by cases e <;> decide
  rw [this]
  exact ⟨fun ⟨u,v,z⟩ => ⟨u,by omega,v⟩,fun ⟨u,v,z⟩ => ⟨u,z,by omega⟩⟩

theorem Loaded.fire (a : Loaded p s x i next) (h : Binary p) (r : Bool)
    (w : Hit p s r t i) : hears r x t := by
  have b : r.toNat≤1 := by cases r <;> decide
  have f := w.2.1
  refine (a.read h r (by omega) ?_).mpr w
  rw [Stream.clock,Loop.period];omega

theorem live (h : Binary p) (s : State) (r : Bool) (t : Nat) :
    hears r (Stream.input p s) t ↔ ∃ i,Hit p s r t i := by
  constructor
  · intro v
    obtain ⟨i,l,u⟩ := Tempo.current p t
    exact ⟨i,((h.ready s i).read h r l u).mp v⟩
  rintro ⟨i,w⟩
  exact (h.ready s i).fire h r w

theorem report (h : Binary p) (n : Nat) (s : State) (r : Bool) (t : Nat) :
    hears r (Flash.input p n s) t ↔ ∃ i,i<n ∧ Hit p s r t i := by
  constructor
  · intro v
    obtain ⟨i,l,u⟩ := Tempo.current p t
    by_cases f : i<n
    · obtain ⟨_,a⟩ := h.finite s f
      exact ⟨i,f,(a.read h r l u).mp v⟩
    have w := Stream.later p n (i-n)
    rw [Nat.add_sub_of_le (by omega)] at w
    have z := no_end (Flash.terminal p n s) r (t-Stream.clock p n)
    rw [hears_add,Nat.add_sub_of_le (by omega)] at z
    exact False.elim (z v)
  rintro ⟨i,l,w⟩
  obtain ⟨_,a⟩ := h.finite s l
  exact a.fire h r w

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
