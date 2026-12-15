import Rule30.CompassGrowthCounterFresh

/-!
The same DECJZ and INC table on the two launches of a fresh source.
Both calibrated addresses are measured before the first instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
open Ruler (frame)
open Stop (odd Live)
open Two (Config)

structure Record where
  data : Row
  edge : Int
  key : Key

def Key.clock (a : Key) (back : Bool) (v : Nat) :=
  (6*a.mass-back.toNat)*a.period+(a.finish-v)

def enter (z : Row) (s : Int) (m v : Nat) : Record :=
  let a := calibrate z s m
  let t := a.clock true v
  ⟨frame z t,s-2*↑t,a⟩

def Record.left (u : Record) :=
  let r := u.key.active
  let d := (u.key.site-r).toNat
  let w := Odometer.first (fun i => u.data (r+1+↑i)) d
  u.key.finish-(d-(w+1))/2

def Record.read (u : Record) : Config PC :=
  if u.data u.key.active then backward u.key.mass u.left
  else forward u.key.mass (length u.key.mass-u.left)

def Record.written (u : Record) := frame u.data 1 u.key.active
def Record.received (u : Record) := frame u.data u.key.lag u.key.aux
def Record.watch (u : Record) :=
  if u.data u.key.active ^^ u.written then
    if u.data u.key.active then Command.start else .copy (!u.received)
  else .more

variable {z : Row} {s : Int} (h : Ready z s) {p : Place}

def Ready.time (h : Ready z s) (p : Place) := (h.key p.mass).clock p.side p.left

def Ready.now (h : Ready z s) (p : Place) : Record :=
  ⟨frame z (h.time p),s-2*↑(h.time p),h.key p.mass⟩

theorem Ready.entered (h : Ready z s) (m v : Nat) :
    enter z s m v=h.now (.back m v) := by
  rw [enter,h.calibrated];rfl

theorem Ready.window (h : Ready z s) (g : Valid p) :
    let q := h.track p.mass
    q.start 0≤q.finish 0-p.left ∧ q.finish 0-p.left≤q.finish 0 ∧
      p.left≤q.finish 0 ∧ (q.finish 0-p.left=q.finish 0 ↔ p.left=0) := by
  let q := h.track p.mass
  have a : q.finish 0=q.start 0+2*budget p.mass := q.size 0
  have b := (q.bounds 0).1
  have u : p.left≤2*budget p.mass := by
    cases p <;> simp only [Place.left,Place.mass,Valid,budget,length] at * <;> omega
  change q.start 0≤q.finish 0-p.left ∧ q.finish 0-p.left≤q.finish 0 ∧ p.left≤q.finish 0 ∧
    (q.finish 0-p.left=q.finish 0 ↔ p.left=0)
  omega

theorem Ready.timed (h : Ready z s) (g : Valid p) :
    2*pause s p.mass<h.time p := by
  let q := h.track p.mass
  have e : pause s p.mass=q.period 0 := rfl
  have b := mass g
  have v : 2*q.period 0<(6*p.mass-p.side.toNat)*q.period 0 :=
    Nat.mul_lt_mul_of_pos_right (by cases p.side <;> simp <;> omega)
      (Nat.lt_trans (Nat.lt_of_lt_of_le (q.bounds 0).1 (q.bounds 0).2.1) (q.bounds 0).2.2)
  rw [e,Ready.time,Key.clock]
  exact Nat.lt_of_lt_of_le v (Nat.le_add_right _ _)

theorem Ready.outgoing (h : Ready z s) {m k : Nat} (g : Valid (.out m k)) :
    let q := h.track m
    let p := Place.out m k
    let u := h.now p
    Live q u.data false (q.finish 0-p.left) ∧
      Pulse.Path u.data u.key.aux (q.d.tip (q.finish 0-p.left)) true ∧
      u.data u.key.aux=odd m := by
  let q := h.track m
  let p := Place.out m k
  let b := 3*m-2
  have a : 0<m := g.1
  have e : Stop.launch (b+1) 0 false=6*m := by simp [Stop.launch,b];omega
  have v : Stop.Valid q (b+1) (.move 0 false (q.finish 0-p.left)) :=
    ⟨(h.window g).1,(h.window g).2.1,fun _ => ⟨rfl,rfl⟩⟩
  have f := Stop.Wave.passing q b v
  have r : Stop.Wave.later q b (.move 0 false (q.finish 0-p.left))=(h.now p).data := by
    rw [Stop.Wave.later,Stop.row,Stop.time,e,Nat.mul_comm,Ready.now,Ready.time,Key.clock,h.finished]
    rfl
  have u : odd b=odd m := decide_eq_decide.mpr (by unfold b;omega)
  rw [r,u] at f
  exact f

theorem Ready.live (h : Ready z s) (g : Valid p) :
    let q := h.track p.mass
    Live q (h.now p).data p.side (q.finish 0-p.left) := by
  cases p with
  | out m k => exact (h.outgoing g).1
  | back m v =>
    let q := h.track m
    let p := Place.back m v
    let b := 3*m-2
    have a : 0<m := g.1
    have e : Stop.launch b 0 true=6*m-1 := by simp [Stop.launch,b];omega
    have f := freely q b (q.finish 0-p.left) (h.window g).1 (h.window g).2.1
    have r : Stop.row q b (.move 0 true (q.finish 0-p.left))=(h.now p).data := by
      rw [Stop.row,Stop.time,e,Nat.mul_comm,Ready.now,Ready.time,Key.clock,h.finished]
      rfl
    rw [r] at f
    exact f

theorem Ready.values (h : Ready z s) (g : Valid p) :
    let u := h.now p
    u.left=p.left ∧ u.read=report p ∧
      u.data u.key.active=p.side ∧
      u.data (u.key.active+2)=decide (p.left=0) ∧
      u.written=(p.side ^^ decide (p.left=0)) := by
  let u := h.now p
  let q := h.track p.mass
  have f := h.live g
  have e : u.left=p.left := by
    change (h.key p.mass).finish-q.measure u.data 0=p.left
    rw [h.finished,Stop.live_read _ f]
    exact Nat.sub_sub_self (h.window g).2.2.1
  have d : u.data u.key.active=p.side := f.2.1
  have c : u.data (u.key.active+2)=decide (p.left=0) :=
    f.2.2.1.trans (decide_eq_decide.mpr (h.window g).2.2.2)
  refine ⟨e,?_,d,c,f.2.2.2.trans (congrArg (fun b => p.side ^^ b) c)⟩
  change u.read=_
  rw [Record.read,d,e]
  change (if p.side then backward p.mass p.left else forward p.mass (length p.mass-p.left))=_
  cases p with
  | out m k =>
    simp only [Place.side,Place.mass,Place.left,report,Bool.false_eq_true,if_false]
    rw [Nat.sub_sub_self g.2]
  | back m v => rfl

theorem Ready.received (h : Ready z s) {m : Nat} (u : 0<m) :
    let w := h.now (test m)
    w.data w.key.aux=odd m ∧ w.received=(!odd m) := by
  have a : Valid (test m) := ⟨u,Nat.le_refl _⟩
  obtain ⟨_,p,b⟩ := h.outgoing a
  have g := p.send
  have e : Pulse.travel (h.now (test m)).key.aux
      ((h.track m).d.tip ((h.track m).finish 0-(test m).left))=(h.now (test m)).key.lag := by
    rw [show (test m).left=0 by simp [test,Place.left],Nat.sub_zero]
    change _=(h.key m).lag
    rw [h.arrival]
    exact (Stop.Wave.delivered _ 0).1
  refine ⟨b,?_⟩
  unfold test at e
  rw [e,b,Bool.xor_true] at g
  exact g

theorem Ready.observed (h : Ready z s) (g : Valid p) :
    (h.now p).watch=expect p := by
  obtain ⟨_,_,b,_,a⟩ := h.values g
  rw [Record.watch,a,b]
  cases p with
  | back m v => simp [Place.side,Place.left,expect]
  | out m k =>
    have e := g.2
    by_cases c : k=length m
    · subst k
      have d : (h.now (.out m (length m))).received=(!odd m) := (h.received g.1).2
      simp [Place.side,Place.left,expect,d]
    simp [Place.side,Place.left,expect,c,show length m-k≠0 by omega]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
