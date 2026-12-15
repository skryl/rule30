import Rule30.DoubleTapeReceiver

/-! No reporting deadline or pulse schedule appears in the receiver.
Read only the raw bit every eleven ticks. Every zero restores the
complete lower half, including the guard. A guard assumption is needed
only at the first high. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def raw (x : Row) (d k : Nat) := run x (11*k) (port d)
def Before (x : Row) (d k : Nat) := ∀ r<k, raw x d r=false
def Onset (x : Row) (d k : Nat) := Before x d k ∧ raw x d k=true
def Qualified (x : Row) (d : Nat) :=
  ∀ k, Onset x d k → Guard (run x (11*k)) d

variable {x : Row} {d k : Nat}

theorem Open.reset (s : Open x d) (off : x (port d)=false) :
    Base x (port d) 26 ∧ x (port d+1)=true := by
  have a (v : Fin 32) : (0xc4c0c4c0:Nat).testBit v.val=true → v.val.testBit 2=false →
      v.val.testBit 0=false ∧ v.val.testBit 1=true ∧ v.val.testBit 3=true := by
    decide +revert +kernel
  have low : (word x (start d) 5).testBit 2=false :=
    (word_bit _ _ (by decide)).trans off
  obtain ⟨f,g,h⟩ := a ⟨word x (start d) 5,short ..⟩ s.2 low
  rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at f
  rw [word_bit _ _ (by decide),Int.natCast_one] at g
  rw [word_bit _ _ (by decide),show start d+↑(3:Nat)=port d+1 by unfold port;omega] at h
  refine ⟨?_,h⟩
  intro i hi
  by_cases e : i<start d
  · rw [s.1 i e,show 24+(i-start d)=26+(i-port d) by unfold port;omega]
  rcases (show i=start d ∨ i=start d+1 by unfold port at hi;omega) with rfl|rfl
  · rw [f,show 26+(start d-port d)=24 by unfold port;omega];decide
  rw [g,show 26+(start d+1-port d)=25 by unfold port;omega];decide

theorem Open.hold (s : Open x d) (h : Before x d k) : Open (run x (11*k)) d := by
  induction k with
  | zero => rw [Nat.mul_zero,run];exact s
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih (fun r hr => h r (by omega))).again (h _ (by omega))

theorem Open.upper (s : Open x d) (h : Before x d (k+1)) :
    let y := run x (11*k)
    Base y (port d) 26 ∧ y (port d)=false ∧ y (port d+1)=true := by
  have a := h k (by omega)
  have b := (s.hold (k:=k) (fun r hr => h r (by omega))).reset a
  exact ⟨b.1,a,b.2⟩

theorem Open.early (s : Open x d) (h : Before x d k) (t : Nat) (hi : t<11*k) :
    ¬lit (run x t) := by
  have a := s.hold (k:=t/11) (fun r hr => h r (by omega))
  have b := a.dark (h _ (by omega)) (t%11) (by omega)
  rwa [←run_add,show 11*(t/11)+t%11=t by omega] at b

theorem Open.report (s : Open x d) (h : Onset x d k) (g : Guard (run x (11*k)) d) :
    first x (11*k+delay d) :=
  ((s.hold h.1).alarm h.2 g).shift (s.early h.1)

theorem Open.silent (s : Open x d) (h : ∀ k, raw x d k=false) :
    ¬detector.eventually x := by
  rintro ⟨t,f⟩
  exact s.early (k:=t+1) (fun r _ => h r) t (by omega) ((detector.read _).mp f)

theorem earliest (h : ∃ k, raw x d k=true) : ∃ k, Onset x d k := by
  obtain ⟨k,e⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ j, j<k ∧ raw x d j=true
    · obtain ⟨j,hj,v⟩ := earlier
      exact ih j hj v
    refine ⟨k,?_,e⟩
    intro j hj
    exact Bool.eq_false_iff.mpr (fun v => earlier ⟨j,hj,v⟩)

theorem Open.eventually (s : Open x d) (qualified : Qualified x d) :
    detector.eventually x ↔ ∃ k, raw x d k=true := by
  constructor
  · intro hit
    apply Classical.byContradiction
    intro never
    exact s.silent (fun k => Bool.eq_false_iff.mpr (fun v => never ⟨k,v⟩)) hit
  intro hit
  obtain ⟨k,e⟩ := earliest hit
  exact ⟨_,(detector.read _).mpr (s.report e (qualified k e)).1⟩

theorem Open.exact (s : Open x d) (qualified : Qualified x d) (t : Nat) :
    first x t ↔ ∃ k, Onset x d k ∧ t=11*k+delay d := by
  constructor
  · intro hit
    have ok : detector.eventually x := ⟨t,(detector.read _).mpr hit.1⟩
    obtain ⟨k,e⟩ := earliest ((s.eventually qualified).mp ok)
    exact ⟨k,e,hit.unique (s.report e (qualified k e))⟩
  rintro ⟨k,e,rfl⟩
  exact s.report e (qualified k e)

/-- At every failed sample the same physical cell can still start a
report by a one-cell intervention. All other cells stay untouched. -/
def pulse (x : Row) (d : Nat) : Row := fun i => if i=port d then true else x i

theorem Open.touch (s : Open x d) (h : Before x d (k+1)) :
    let z := run x (11*k)
    z (port d)=false ∧ pulse z d (port d)=true ∧
    (∀ i≠port d, pulse z d i=z i) ∧
    (∀ t<11*k, ¬detector.fires (run x t)) ∧ first (pulse z d) (delay d) := by
  let z := run x (11*k)
  obtain ⟨base,off,g⟩ := s.upper h
  have upper : pulse z d (port d+1)=true := by rw [pulse,if_neg (by omega)];exact g
  have ready : Open (pulse z d) d := by
    apply opened _ upper
    intro i hi
    rw [pulse,if_neg (by omega)]
    exact base _ hi
  exact ⟨off,if_pos rfl,fun i ne => if_neg ne,
    fun t ht hit => s.early (k:=k) (fun i hi => h i (by omega)) t ht ((detector.read _).mp hit),
    ready.alarm (if_pos rfl) (.inl upper)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
