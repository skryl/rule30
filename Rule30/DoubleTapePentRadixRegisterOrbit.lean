import Rule30.DoubleTapePentRadixRegisterLoop

/-!
Two optional flips at the same site per pass, including no flips
on any pass. The edited orbit is defined directly on physical rows.
The logical two-bit recurrence is then proved for that orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
set_option Elab.async false

abbrev Changes := Nat → Bits
def quiet : Changes := fun _ => (false,false)
def modify (x : Row) (d : Bool) := if d then Recurrent.toggle x (-256) else x
def head (x : Row) (m : Bits) := modify (run x 555) m.1
def last (x : Row) (m : Bits) := modify (run (head x m) 4) m.2

def rows (p : Program) (s : State) (e : Changes) : Nat → Row
  | 0 => seed p s
  | i+1 => run (last (rows p s e i) (e i)) 6007

def within (x : Row) (m : Bits) (u : Nat) :=
  if u<555 then run x u else if u<559 then run (head x m) (u-555)
    else run (last x m) (u-559)

def orbit (p : Program) (s : State) (e : Changes) (t : Nat) :=
  within (rows p s e (t/6566)) (e (t/6566)) (t%6566)

def toggle (q m : Bits) := (q.1 ^^ m.1,q.2 ^^ m.2)
def state (p : Program) (s : State) (e : Changes) : Nat → State
  | 0 => s
  | i+1 => result (p i) (toggle (pins (state p s e i)) (e i))

def stored (p : Program) (s : State) (e : Changes) (i : Nat) := pins (state p s e i)
def serial (p : Program) (s : State) (e : Changes) (i : Nat) := toggle (stored p s e i) (e i)

variable {p : Program} {i u : Nat} {s : State} {e : Changes} {x : Row} {a : Bool}

theorem modify_one (x : Row) (d : Bool) (j : Int) :
    modify x d j≠x j ↔ d=true ∧ j= -256 := by
  cases d <;> simp [modify,Recurrent.toggle_one]

theorem modify_eq (h : x (-256)=a) (d : Bool) : modify x d=replace x (a ^^ d) := by
  funext j
  by_cases w : j= -256 <;> cases d <;> simp [modify,replace,Recurrent.toggle,w,h]

theorem Ready.head (h : Ready p i x s) (m : Bits) :
    Register.head x m=replace (run x 555) ((pins s).1 ^^ m.1) :=
  modify_eq h.first.read _

theorem Ready.last (h : Ready p i x s) (m : Bits) :
    Register.last x m=Register.write (run x 555) (toggle (pins s) m) := by
  rw [Register.last,h.head,Register.write,toggle]
  exact modify_eq (h.first.accept _).read m.2

theorem Ready.finish (h : Ready p i x s) (m : Bits) :
    Last (Register.last x m) (supplyAt p i) (toggle (pins s) m) := by
  rw [h.last]
  exact h.first.enter _

theorem Ready.serial (h : Ready p i x s) (m : Bits) :
    Register.head x m (-256)=((pins s).1 ^^ m.1) ∧
    run (Register.head x m) 4 (-256)=(pins s).2 ∧
    Register.last x m (-256)=((pins s).2 ^^ m.2) := by
  rw [h.head,h.last]
  exact ⟨rfl,(h.first.accept _).read,rfl⟩

theorem ready (p : Program) (s : State) (e : Changes) (i : Nat) :
    Ready p i (rows p s e i) (state p s e i) := by
  induction i with
  | zero => exact Stream.start _ _
  | succ i ih => exact (ih.finish (e i)).send

theorem at_time (p : Program) (s : State) (e : Changes) (i : Nat) (h : u<6566) :
    orbit p s e (6566*i+u)=within (rows p s e i) (e i) u := by
  rw [orbit,show (6566*i+u)/6566=i by omega,show (6566*i+u)%6566=u by omega]

theorem sample (p : Program) (s : State) (e : Changes) (i : Nat) :
    orbit p s e (6566*i+545) (-253)=(stored p s e i).1 ∧
    orbit p s e (6566*i+545) (-250)=(stored p s e i).2 ∧
    orbit p s e (6566*i+555) (-256)=(serial p s e i).1 ∧
    run (orbit p s e (6566*i+555)) 4 (-256)=(stored p s e i).2 ∧
    orbit p s e (6566*i+559) (-256)=(serial p s e i).2 := by
  rw [at_time _ _ _ _ (u:=545) (by decide),at_time _ _ _ _ (u:=555) (by decide),
    at_time _ _ _ _ (u:=559) (by decide)]
  have h := ready p s e i
  exact ⟨h.pair.1,h.pair.2,h.serial _⟩

theorem control (p : Program) (s : State) (e : Changes) (i : Nat) :
    Pent.read (orbit p s e (6566*(i+1)))=result (p i) (serial p s e i) := by
  rw [←Nat.add_zero (6566*(i+1)),at_time _ _ _ _ (by decide)]
  have h : Stream.Ready (script p) (i+1) _ _ := ready p s e (i+1)
  exact h.2.readout

theorem rows_quiet (p : Program) (s : State) (i : Nat) :
    rows p s quiet i=run (seed p s) (6566*i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rows,ih]
    change run (run (run (run (seed p s) (6566*i)) 555) 4) 6007=_
    rw [←run_add,←run_add,←run_add,show 6566*i+555+4+6007=6566*(i+1) by omega]

theorem unedited (p : Program) (s : State) (t : Nat) :
    orbit p s quiet t=run (seed p s) t := by
  have u (z : Row) (n : Nat) : within z (false,false) n=run z n := by
    rw [within];split
    · rfl
    split
    · change run (run z 555) (n-555)=_
      rw [←run_add,Nat.add_sub_of_le (by omega)]
    change run (run (run z 555) 4) (n-559)=_
    rw [←run_add,←run_add,show 555+(4+(n-559))=n by omega]
  rw [orbit,quiet,rows_quiet,u,←run_add,Nat.div_add_mod]

theorem emissions (p : Program) (s : State) (e : Changes) :
    FiveRead.Emissions (orbit p s e) (fun i => state p s e (i+1)) := by
  intro i
  have h := ready p s e i
  refine ⟨script p,i+1,_,(h.finish (e i)).answer,?_⟩
  intro t l u
  rw [at_time _ _ _ _ u,within,if_neg (by omega),if_neg (by omega),←run_add,
    show 104+(t-663)=t-559 by omega]

theorem detected (p : Program) (s : State) (e : Changes) (q : State) (t : Nat) :
    FiveRead.complete q (FiveRead.read (orbit p s e)) t ↔
      ∃ i,t=6566*i+6069 ∧ result (p i) (serial p s e i)=q :=
  (emissions p s e).view.events q t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
