import Rule30.TwoSixValveRelayRun

/-!
A concrete stored program and one physical edit at an arbitrarily
late iteration. Normally INC-X, DEC-X repeat forever. Toggling the
stored 2 to 3 puts the mass in Y. The next DEC-X takes its zero
branch into HALT. Every later instruction sees the resulting state.
The claim concerns the active record at instruction checkpoints.
-/
namespace Rule30.Two.Six.Valve.Relay.Loop
open Ray.Field (Board)

def table : Ray.Table 2 := fun q =>
  if q=0 then .incX 1 else if q=1 then .decX 0 2 else .halt

def start : Ray.State 2 := ⟨0,0,0⟩
def state (e : Bool) : Ray.State 2 := if e then ⟨1,0,1⟩ else ⟨1,1,0⟩
def stop : Ray.State 2 := ⟨2,0,1⟩

theorem even (k : Nat) : iterateSource (Two.step table) start (2*k)=start := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,iterateSource,iterateSource]
    exact ih

theorem odd (k : Nat) : iterateSource (Two.step table) start (2*k+1)=state false := by
  rw [Log.next_step,even]
  rfl

theorem never (n : Nat) : ¬Two.stopped table (iterateSource (Two.step table) start n) := by
  have l : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases l with q|q
  · rw [q,even,Two.stopped];decide
  · rw [q,odd,Two.stopped];decide

theorem answer (e : Bool) (n : Nat) :
    Two.stopped table (iterateSource (Two.step table) (state e) n) ↔ e=true ∧ 0<n := by
  cases e with
  | false =>
    have a := never (n+1)
    rw [iterateSource,show Two.step table start=state false from rfl] at a
    simp [a]
  | true =>
    cases n with
    | zero => rw [Two.stopped];decide
    | succ n =>
      have g : Two.stopped table stop := rfl
      rw [iterateSource,show Two.step table (state true)=stop from rfl,Two.fixed g]
      simp [g]

theorem convert {w : List Nat} (h : data w=digit 2) : data (modify true w)=digit 3 := by
  cases w with
  | nil => exact False.elim ((show data [] 0≠digit 2 0 from by decide) (congrFun h 0))
  | cons b xs =>
    have a : b=2 := congrFun h 0
    subst b
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      have l : 6≤6^(i+1) := Nat.pow_le_pow_right (by decide : 0<6) (show 1≤i+1 by omega)
      have e := congrFun h (i+1)
      change data (2::xs) (i+1)=_
      rw [e,digit,digit,Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]

def entry (k : Nat) := iterateSource (Finite.step table) (Finite.initial start) (2*k)
def source (k : Nat) := here table start (2*k)
def contact (k : Nat) := (station (source k)).out
def future (k : Nat) (e : Bool) := step (source k) e
def row (k : Nat) (e : Bool) (n : Nat) := iterateSource ALU.dispatch (future k e) n
def tick (k : Nat) := date table start (2*k)+clock (source k)

theorem initial (k : Nat) : Live (source k) table (entry k) :=
  ⟨ready table start _,available table start _⟩

theorem record (k : Nat) (e : Bool) :
    Finite.view (Relay.next table (entry k) e)=Six.encode (state e) := by
  obtain ⟨a,b,_⟩ := Finite.record table start (2*k+1)
  rw [odd,Log.next_step] at a b
  change (Finite.step table (entry k)).1=1 at a
  change data (Finite.step table (entry k)).2=digit 2 at b
  rw [Relay.next]
  cases e with
  | false =>
    rw [unchanged,Finite.view,a,b]
    rfl
  | true =>
    rw [adjust,Finite.view]
    simp only [a,convert b]
    rfl

theorem installed (k : Nat) :
    (contact k).row=(install (Log.input table start)).after (tick k) ∧
      date table start (2*k)<tick k ∧ tick k<date table start (2*k+1) :=
  by
    simp only [contact,tick,source]
    exact physical table start (2*k)

theorem late (k : Nat) : 2*k<tick k := by
  have a (j : Nat) : j≤date table start j := by
    induction j with
    | zero => omega
    | succ j ih => exact Nat.lt_of_le_of_lt ih (later_date table start _)
  exact Nat.lt_of_le_of_lt (a _) (installed k).2.1

theorem one_cell (k : Nat) (j : Int) :
    ((contact k).input true).row j≠((contact k).input false).row j ↔
      j=(contact k).row.tap (contact k).start := (contact k).exact j

theorem live (k : Nat) (e : Bool) :
    Live (future k e) table (Relay.next table (entry k) e) :=
  ((cycle (initial k)).feedback e).1

theorem persistent (k : Nat) (e : Bool) (n : Nat) :
    Log.halt (row k e n) ↔ e=true ∧ 0<n :=
  ((live k e).trajectory (record k e) n).2.2.2.2.1.trans (answer e n)

private theorem reading {s : Board} {z : Log.Entry 2} {u : Ray.State 2}
    (h : Live s table z) (a : Finite.view z=Six.encode u) :
    (signal s 2).row (-2)=Valve.value u (Ray.selects (table u.pc)) := by
  have t := (h.trajectory a 0).2.2.2.2.2
  simp only [iterateSource] at t
  exact t

theorem reply (k : Nat) (e : Bool) :
    (signal (future k e) 2).row (-2)=e := by
  have g := reading (live k e) (record k e)
  have u : ∀ j, Valve.value (state j) (Ray.selects (table (state j).pc))=j := by decide
  rw [u] at g
  exact g

theorem orbit (k : Nat) (e : Bool) :
    ∃ d : Nat, 0<d ∧ ∀ n, row k e n=((contact k).input e).after
        (d+Log.time (future k e) n) ∧
      d+Log.time (future k e) n<d+Log.time (future k e) (n+1) := by
  obtain ⟨d,l,b⟩ := ((cycle (initial k)).feedback e).2
  change future k e=((contact k).input e).after d at b
  refine ⟨d,l,fun n => ?_⟩
  obtain ⟨a,u⟩ := (live k e).physical n
  exact ⟨by rw [row,a,←Log.after_add,←b],Nat.add_lt_add_left u _⟩

end Rule30.Two.Six.Valve.Relay.Loop
