import Rule30.DoubleTapeProbeStream

/-! Two isolated initial switches can select a conditional joint
subtraction. Later turns use their own evolving inputs. With a common
upper bound on the durations, one finite detector sees the actual
terminal borrow at every boundary and stays silent at other ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Stream
set_option Elab.async false

def input (m : Nat) (p : Series) (r : Registers) (n : Nat) (a b : Bool) :=
  load n a b (r.make (tape m p 0))
def date (r : Registers) (n : Nat) := 404*(n+1)+r.period
def room (m : Nat) (r : Registers) := r.period+1616≤1212*m
def bounded (m : Nat) (p : Series) := ∀ i, room m (p i)
def alarm (m : Nat) := Safe.alarm (3*m)

variable {m i n t : Nat} {x : Row} {p : Series} {r : Registers} {q : Bool}

theorem room.fourteen (r : Registers) (a : r.a.k≤47) (b : r.b.k≤47) : room 14 r := by
  rw [room,Registers.period,Register.period,Register.period,
    Register.duration,Register.duration]
  omega

theorem input.start (m : Nat) (p : Series) (r : Registers) (n : Nat) (lt : n<4)
    (a b : Bool) :
    let x := input m p r n a b
    run x (404*n+11) 11=table a b n ∧
    r.Trace (run x (404*(n+1))) (table a b n) ∧
    Node m p 0 (run x (date r n)) (r.gate (table a b n)) := by
  obtain ⟨e,l,f⟩ := load.send n lt a b (r.make (tape m p 0))
  obtain ⟨v,g⟩ := Registers.send (r:=r) l f
  have out := v.output
  rw [v.result] at out
  refine ⟨e,v,?_⟩
  rw [date,run_add]
  exact ⟨g,out⟩

theorem input.switch (m : Nat) (p : Series) (r : Registers) (n : Nat)
    (a b : Bool) (j : Int) :
    (input m p r n false b j≠input m p r n true b j ↔ j=10) ∧
    (input m p r n a false j≠input m p r n a true j ↔ j=211) :=
  ⟨load.near ..,load.remote ..⟩

theorem input.blank (m : Nat) (p : Series) (r : Registers) (n : Nat)
    (a b : Bool) (j : Int) (hi : 211<j) : input m p r n a b j=false := by
  rw [input,load,if_neg (by omega),relay.blank _ _ _ hi]

theorem input.periodic (m : Nat) (r : Registers) (n : Nat) (lt : n<4)
    (a b : Bool) {k : Nat} (pos : 0<k)
    (e : ∀ j, i≤j → p (j+k)=p j) : Pulse.eventuallyRepeats (input m p r n a b) :=
  (input.start m p r n lt a b).2.2.periodic pos e

theorem input.and_gate (m : Nat) (p : Series) (r : Registers) (a b : Bool) :
    let x := input m p r 3 a b
    run x 1223 11=(a && b) ∧
    r.Trace (run x 1616) (a && b) ∧
    Node m p 0 (run x (1616+r.period)) (r.gate (a && b)) :=
  input.start m p r 3 (by decide) a b

private theorem active (q : Bool) : closed q=0 ↔ q=true := by cases q <;> decide

theorem Node.exact (h : Node m p i x q) (f : room m (p i)) (lt : t<period m (p i)) :
    (alarm m).fires (run x t) ↔ t=0 ∧ q=true := by
  have close : period m (p i)≤808*(3*m)+1 := by
    unfold period delay
    unfold room at f
    omega
  rw [alarm,h.here.exact h.step.2.here close lt,active]

theorem Node.detect (h : Node m p 0 x q) (f : bounded m p) (t : Nat) :
    (alarm m).fires (run x t) ↔ ∃ i, t=clock m p i ∧ reset (run x (clock m p i))=true := by
  constructor
  · intro z
    have cover (j : Nat) (le : t<clock m p j) :
        ∃ i, t=clock m p i ∧ reset (run x (clock m p i))=true := by
      induction j with
      | zero => rw [clock] at le;omega
      | succ j ih =>
        by_cases lo : t<clock m p j
        · exact ih lo
        rw [clock] at le
        have a := (h.advance j).exact (f j) (t:=t-clock m p j) (by omega)
        rw [←run_add,show clock m p j+(t-clock m p j)=t by omega] at a
        obtain ⟨e,v⟩ := a.mp z
        exact ⟨j,by omega,v⟩
    have a := later m p 0 (t+1)
    rw [clock,Nat.zero_add] at a
    exact cover (t+1) a
  rintro ⟨i,rfl,v⟩
  exact (h.advance i).here.hits.mpr ((active _).mpr v)

theorem input.early (p : Series) (f : room m r) (n : Nat) (lt : n<4)
    (a b : Bool) (t : Nat) (le : t≤date r n) :
    (alarm m).fires (run (input m p r n a b) t) ↔
      t=date r n ∧ table a b n=true ∧ r.a.value=0 ∧ r.b.value=0 := by
  have h := (input.start m p r n lt a b).2.2
  by_cases e : t=date r n
  · subst t
    rw [alarm,h.here.hits,active,Registers.gate.true_iff]
    simp
  apply iff_of_false _ (fun u => e u.1)
  intro hit
  have first := Safe.hit.mp hit
  have last := h.here
  rw [show date r n=t+(date r n-t) by omega,run_add] at last
  have gap := first.gap last (by unfold room at f;unfold date;omega)
  omega

theorem input.first_and (p : Series) (f : room m r) (a b : Bool)
    (t : Nat) (le : t≤1616+r.period) :
    (alarm m).fires (run (input m p r 3 a b) t) ↔
      t=1616+r.period ∧ a=true ∧ b=true ∧ r.a.value=0 ∧ r.b.value=0 := by
  rw [input.early p f 3 (by decide) a b t le,
    show table a b 3=(a && b) by rfl,Bool.and_eq_true,and_assoc]
  rfl

theorem input.exact (f : bounded m p) (g : room m r) (n : Nat) (lt : n<4)
    (a b : Bool) (t : Nat) :
    let x := input m p r n a b
    (alarm m).fires (run x t) ↔
      ∃ i, t=date r n+clock m p i ∧ reset (run x t)=true := by
  dsimp only
  by_cases lo : t<date r n
  · rw [input.early p g n lt a b t (by omega)]
    exact iff_of_false (fun z => by omega) (by rintro ⟨_,_,_⟩;omega)
  have h := (input.start m p r n lt a b).2.2
  have u := h.detect f (t-date r n)
  rw [←run_add,show date r n+(t-date r n)=t by omega] at u
  rw [u]
  apply exists_congr
  intro i
  rw [←run_add]
  constructor
  · rintro ⟨e,v⟩
    rw [show t=date r n+clock m p i by omega]
    exact ⟨rfl,v⟩
  rintro ⟨e,v⟩
  exact ⟨by omega,e ▸ v⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Stream
