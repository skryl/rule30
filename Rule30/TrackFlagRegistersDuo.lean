import Rule30.TrackFlagRegistersBound

/-! A two-neighbor realization with the small register bound.
The exact same read decisions hold at every tick, and the shift
clock supplies the sites. -/
namespace Rule30.TrackFlag.Slate.Registers
open DoubleRelay.Bobbin.Track
open Walk
set_option Elab.async false
set_option maxHeartbeats 220000

structure Sensor (p : CTS.Program) where
  front : Duo.Small.State
  pending : Bool
  buffer : Buffer p

def next (s : Sensor p) (u : Duo.Sight) : Sensor p × Bool :=
  let d := if s.pending then push s.buffer u.1 else (s.buffer,false)
  (⟨Duo.Small.next s.front u,Duo.Small.emit s.front u,d.1⟩,d.2)

def state (p : CTS.Program) (f : Nat → Duo.Sight) : Nat → Sensor p
  | 0 => ⟨.idle none,false,fresh p⟩
  | t+1 => (next (state p f t) (f t)).1

def report (p : CTS.Program) (f : Nat → Duo.Sight) (t : Nat) :=
  (next (state p f t) (f t)).2

def read (b : Nat) (x : Row) (t : Nat) : Duo.Sight :=
  (run x t (Shift.address b t),run x t (Shift.address b t+1))

def expand (s : Sensor p) : Feed.Receiver p := ⟨s.front,s.pending,image s.buffer⟩

theorem emulates (s : Sensor p) (u : Duo.Sight) :
    (expand (next s u).1,(next s u).2)=Feed.transition (expand s) u := by
  have y := pushed s.buffer u.1
  have a := congrArg Prod.fst y
  have b := congrArg Prod.snd y
  cases g : s.pending <;> simp only [next,expand,Feed.transition,Feed.sample,g,
    Bool.false_eq_true,if_false,if_true]
  dsimp only at a b
  rw [a,b]

theorem same (p : CTS.Program) (f : Nat → Duo.Sight) (t : Nat) :
    expand (state p f t)=Feed.state p f t := by
  induction t with
  | zero => simp only [state,expand,clear,Feed.state,Feed.initial]
  | succ t ih =>
    rw [state,Feed.state,←ih,←emulates]

theorem reports (p : CTS.Program) (x : Row) (t : Nat) :
    report p (read (Shift.strobe p) x) t=Feed.hit p (Feed.input (Glide.P p) x) t := by
  have a : read (Shift.strobe p) x=Feed.input (Glide.P p) x := by
    funext j
    rw [read,Shift.route]
    rfl
  rw [a,report,Feed.hit,←same,←emulates]

def states (p : CTS.Program) := 14*2*count p

def packed (s : Sensor p) : Fin (states p) :=
  pair (pair (Duo.Small.pack s.front) (flag s.pending)) (key s.buffer)

theorem distinguish {s t : Sensor p} (h : packed s=packed t) : s=t := by
  rcases s with ⟨i,j,k⟩
  rcases t with ⟨u,v,w⟩
  have z := split h
  obtain ⟨a,b⟩ := split z.1
  have y := congrArg Duo.Small.unpack a
  simp only [Duo.Small.roundTrip] at y
  have d := bit b
  have c := unique z.2
  dsimp only at d c
  rw [y,d,c]

theorem factor {k : Nat} (h : count p≤2^k) : states p≤2^(k+5) := by
  rw [states,Nat.pow_add,Nat.mul_comm (2^k)]
  exact Nat.mul_le_mul (by decide) h

theorem bound : states Fixed.source≤2^88 ∧ states Twin.Fixed.program≤2^77 := by
  exact ⟨factor eight,factor twin⟩

theorem criterion (p : CTS.Program) (x : Row) (cut : Nat) :
    (∃t,cut<t ∧ report p (read (Shift.strobe p) x) t=true) ↔
      ∃t,cut<t ∧ Feed.hit p (Feed.input (Glide.P p) x) t=true := by
  simp only [reports]

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ report Fixed.source (read (Shift.strobe Fixed.source) x) t=true) ↔
      Two.CM.Terminates p s :=
  (criterion _ _ cut).trans (Feed.cm2 p s cut)

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ report Twin.Fixed.program (read (Shift.strobe Twin.Fixed.program) x) t=true) ↔
      Two.CM.Terminates p s :=
  (criterion _ _ cut).trans (Feed.twinCM p s cut)

end Rule30.TrackFlag.Slate.Registers
