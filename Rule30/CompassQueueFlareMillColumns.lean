import Rule30.CompassQueueFlareMillMotion

/-!
Two detectors at a station, with no external selection of ticks.
Three consecutive zeros at its pin finish fifteen ticks before
the first double zero at its clock. The last bit of the triple
is the one on which a veto will act.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
open Center.Reverse (word short)
open Column (Heartbeat.breaks)
set_option Elab.async false

def rise (k : Nat) := 22+572*k
def pinAt (k : Nat) := 24+572*k
def event (k : Nat) := 39+572*k
def clock (p : Nat) : Int := 2+286*↑p
def pin (p : Nat) : Int := 10+286*↑p
def localRow (x : Row) (p : Nat) := slide x (286*↑p)
def trace (x : Row) (a : Int) (t : Nat) := run x t a

def triple (f : Nat → Bool) (t : Nat) :=
  2≤t ∧ f (t-2)=false ∧ f (t-1)=false ∧ f t=false
def double (f : Nat → Bool) (t : Nat) :=
  1≤t ∧ f (t-1)=false ∧ f t=false
def First (P : Nat → Prop) (t : Nat) := P t ∧ ∀ j<t,¬P j
def Station (x : Row) (k : Nat) := Cut.Wide x (base k) true true

variable {n k t p i j r : Nat} {x : Row}

theorem localTrace (x : Row) (p : Nat) (a : Int) :
    trace (localRow x p) a=trace x (a+286*↑p) := by
  funext t
  rw [trace,localRow,slideRun];rfl

theorem Station.down (s : Station x k) (l : p≤k) : Station (localRow x p) (k-p) := by
  intro q u
  rw [localRow,slide,s _ (by unfold base at *;omega)]
  congr 1
  unfold base;omega

theorem Station.armed (s : Station x k) : Armed x (site 0) := by
  cases k with
  | zero => exact (Cut.Wide.cell s).armed
  | succ k =>
    have a : Bell.Crest.Scan.Relay.Cell x 9 false true := by
      intro q u
      rw [s _ (by unfold base;omega),Bell.Crest.Scan.Relay.ordinary,
        Bell.Crest.Scan.Relay.field,if_neg (by unfold base;omega),if_neg (by unfold base;omega)]
      exact same (by unfold base;omega)
    exact a.armed

theorem Station.alarm (s : Station x k) : first x (event k+1) := by
  rw [Station,anchorEq] at s
  rw [show event k+1=40+286*(2*k) by unfold event;omega]
  exact s.cell.report (by decide)

theorem Station.missing (s : Station x k) : Column.Heartbeat.breaks x (event k) :=
  Column.Heartbeat.missing s.armed s.alarm

theorem Station.pair (s : Station x k) : First (double (trace x 2)) (event k) := by
  have z := s.missing
  rw [show event k=event k-1+1 by unfold event;omega,
    Column.Heartbeat.pair_time s.armed] at z
  refine ⟨⟨by unfold event;omega,z.1.1,?_⟩,?_⟩
  · have a := z.1.2
    rw [Nat.sub_add_cancel (by unfold event;omega : 1≤event k)] at a
    exact a
  rintro j l ⟨u,b,c⟩
  apply z.2 (j-1) (by omega)
  exact ⟨b,by rw [Nat.sub_add_cancel u];exact c⟩

theorem Station.signal (s : Station x k) : Cut.PulseAt (run x (rise k)) 9 false := by
  rw [Station,anchorEq] at s
  have a := s.single (by decide) (by decide)
  rw [show Bell.Crest.Scan.Relay.listen (2*k)=rise k by
    unfold Bell.Crest.Scan.Relay.listen rise;omega,decide_eq_false (by omega : (2*k)%2≠1)] at a
  exact a

theorem Station.raw (s : Station x k) : run x (pinAt k) 10=false := by
  rw [show pinAt k=rise k+2 by unfold rise pinAt;omega,run_add]
  exact (Cut.panelContact (Cut.contact s.signal)).2.2.2.2

private def gap (i : Nat) := [2,1,0,0,0,1,0,0,2,1,0][i]!

private theorem nextHigh : ∀ i : Fin 11, i.val+gap i.val<11 ∧ gap i.val≤2 ∧
    ∀ a : Fin 16,(standby (i.val+gap i.val)).testBit a.val=true → a.val.testBit 1=true := by
  decide +kernel

/-- Every interval of three ticks starting strictly before the
    release contains a high at site 10. Its position is certified
    from the overapproximation of all incoming extensions. -/
theorem preHigh {m : Nat} (a : Armed x (site 0))
    (s : ∀ j<m, ¬release x (site 0) j) (l : t<11*m) :
    ∃ e≤2,run x (t+e) 10=true := by
  let i : Fin 11 := ⟨t%11,by omega⟩
  obtain ⟨b,c,f⟩ := nextHigh i
  have w := ((a.hold (k:=t/11) (fun j v => s _ (by omega))).prefix _ (Nat.le_of_lt b)).2
  rw [←run_add,show 11*(t/11)+(i.val+gap i.val)=t+gap i.val by dsimp [i];omega] at w
  have u := f ⟨word (run x (t+gap i.val)) (site 0) 4,short ..⟩ w
  dsimp only at u
  rw [Center.word_bit _ _ (by decide)] at u
  exact ⟨_,c,u⟩

theorem noTriple {m : Nat} (a : Armed x (site 0))
    (s : ∀ j<m, ¬release x (site 0) j) (l : t<11*m+2) : ¬triple (trace x 10) t := by
  rintro ⟨v,h,g,f⟩
  obtain ⟨e,b,p⟩ := preHigh a s (t:=t-2) (by omega)
  rcases show e=0 ∨ e=1 ∨ e=2 by omega with rfl|rfl|rfl
  · exact Bool.false_ne_true (h.symm.trans p)
  · rw [show t-2+1=t-1 by omega] at p;exact Bool.false_ne_true (g.symm.trans p)
  rw [Nat.sub_add_cancel v] at p
  exact Bool.false_ne_true (f.symm.trans p)

theorem Station.triple (s : Station x k) : First (Mill.triple (trace x 10)) (pinAt k) := by
  have a := Cut.contact s.signal
  have u : run x (rise k) 10=false := (Cut.openWest a 10 (by decide)).trans (by decide)
  have b := (Cut.panelContact a).1
  rw [←run_add] at b
  obtain ⟨j,p,e⟩ := (s.armed.exact _).mp s.alarm
  unfold flightTime event at e
  refine ⟨⟨by unfold pinAt;omega,?_,?_,s.raw⟩,fun _ l =>
    noTriple s.armed p.2 (by unfold pinAt at l;omega)⟩
  · rw [show pinAt k-2=rise k by unfold pinAt rise;omega];exact u
  rw [show pinAt k-1=rise k+1 by unfold pinAt rise;omega];exact b

theorem Station.columns (s : Station x k) (l : p≤k) :
    First (Mill.triple (trace x (pin p))) (pinAt (k-p)) ∧
    First (double (trace x (clock p))) (event (k-p)) := by
  have a := (s.down l).triple
  have b := (s.down l).pair
  rw [localTrace] at a b
  exact ⟨a,b⟩

theorem Station.earlier (s : Station x k) (l : j<k) : run x (pinAt j) 10=true := by
  have h := Bell.Crest.Scan.Relay.waiting s.armed (2*j) (fun _ u =>
    s.alarm.2 _ (by unfold Bell.Crest.Scan.Relay.listen at u;unfold event;omega))
  rw [show pinAt j=Bell.Crest.Scan.Relay.listen (2*j)+2 by
    unfold pinAt Bell.Crest.Scan.Relay.listen;omega,run_add]
  exact (Cut.panelContact h.2).2.2.2.2

theorem armedIdle (n : Nat) (l : p≤last n n) : Armed (localRow (idle n) p) (site 0) := by
  have a : Bell.Crest.Scan.Relay.Cell (localRow (idle n) p) 9 false true := by
    intro u b
    rw [localRow,slide,idle,if_pos (by unfold bound gate;omega),Bell.Crest.Scan.Relay.ordinary]
    exact same (by omega)
  exact a.armed

theorem stableColumn (n t : Nat) (l : p≤last n n) :
    trace (idle n) (clock p) t=Column.Heartbeat.high 0 t := by
  rw [trace,background _ _ (by unfold clock bound gate;omega),Column.Heartbeat.high,Column.idle]
  exact same (by unfold Column.offset site clock;omega)

theorem noPair (n t : Nat) (l : p≤last n n) : ¬double (trace (idle n) (clock p)) t := by
  rintro ⟨u,a,b⟩
  rw [stableColumn _ _ l] at a b
  have f := Column.uninterrupted (z:=Column.offset 0 (t-1)) (by unfold Column.offset site;omega)
  rcases f with v|v
  · exact Bool.false_ne_true (a.symm.trans v)
  rw [show Column.offset 0 (t-1)+39=Column.offset 0 t by unfold Column.offset;omega] at v
  exact Bool.false_ne_true (b.symm.trans v)

theorem silentIdle (n : Nat) (l : p≤last n n) : ¬rings (localRow (idle n) p) := by
  intro e
  obtain ⟨t,a,b⟩ := (Column.equivalence (armedIdle n l)).mpr e
  have z : double (trace (localRow (idle n) p) 2) (t+1) := ⟨by omega,a,b⟩
  rw [localTrace] at z
  exact noPair _ _ l z

theorem noPin (n t : Nat) (l : p≤last n n) : ¬triple (trace (idle n) (pin p)) t := by
  have a := armedIdle n l
  have b : ∀ j<t+1,¬release (localRow (idle n) p) (site 0) j :=
    fun j _ z => silentIdle _ l (a.detector.mpr ⟨j,z⟩)
  have e := noTriple a b (t:=t) (by omega)
  rw [localTrace] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
