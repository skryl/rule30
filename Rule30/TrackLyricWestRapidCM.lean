import Rule30.TrackLyricWestRapidRun

/-! Both universal eight-rule compilers. The input-independent reader
advances through the actual commands. Its sole report is a raw high
strictly later than the genuine terminal launch and cubic in that
launch's strobe count. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1400

theorem productive (P : Word) : 0<(Queue.production (Shape.table P) 0 true).length := by
  exact (Empty.writes P).1

theorem universal (P w : Word) (l : ∃v,w=true::v) :
    let p := Shape.table P
    reports p ((Queue.code p).row w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  obtain ⟨v,rfl⟩ := l
  exact all _ _ (productive P)

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    reports Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (universal Fixed.P _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    reports Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (universal Twin.Fixed.P _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

variable {p : CTS.Program} {w v : Word} {k t : Nat}

theorem afterLaunch (o : opening p w k t) (i d : Nat) :
    t<date p (t/period p) i d := by
  have h : t/period p<Slots.lag (t/period p) d := by
    have e : 0<(8:Nat)^Digits.first (t/period p) := Nat.pow_pos (by decide)
    unfold Slots.lag;split <;> omega
  have z : period p*(t/period p)=t := by
    have e := Nat.mod_add_div t (period p)
    rw [Clock.sync o,Nat.zero_add] at e
    exact e
  rw [date,strobe]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq z.symm) (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_lt_of_le h (Nat.le_add_left ..)) (positive p))

theorem deadline (o : opening p w k t) (b : line p w k=[]) :
    t/period p+1≤8^k := by
  have e := (measured o).2
  rw [b,scale,Queue.body,Nat.mul_one] at e
  omega

theorem unique (g : 0<(Queue.production p 0 true).length)
    (r : reports p ((Queue.code p).row (true::v))) :
    ∃k t d,opening p (true::v) k t ∧ line p (true::v) k=[] ∧ t<d ∧
      d<262144*period p*period p*(t/period p+1)^3 ∧
      d<262144*period p*period p*512^k ∧
      trace p (true::v) d=true ∧ rings p (trace p (true::v)) d ∧
      ∀s,rings p (trace p (true::v)) s → s=d := by
  obtain ⟨k,t,i,o,b,l,h⟩ := required (by simp) (kickoff p v g) r
  have c := cubic l (by decide : 5<8)
  refine ⟨k,t,_,o,b,afterLaunch o i 5,c,Nat.lt_of_lt_of_le c ?_,h⟩
  apply Nat.mul_le_mul_left
  rw [show (512:Nat)=8^3 by decide,←Nat.pow_mul,Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (deadline o b) _

end Rule30.TrackLyric.West.Rapid
