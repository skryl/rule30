import Rule30.CompassGrowthCounterRacePairTagShiftColumnBoard

/-!
An all-tick observer. Starting with no samples, push the raw bit
at site 8 every tick. Once the register is full the output is idle,
a first or second command carrying its head, or empty. All outputs
agree with the ordinary cyclic tag computation, up to and including
the first empty command or for the entire continuing trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column

inductive Token where
  | idle
  | firstRead (b : Bool)
  | secondRead (b : Bool)
  | empty
deriving DecidableEq

def receive (f : Signal) (t : Nat) : Token :=
  match gate f t with
  | 1 => .firstRead (headBit f t)
  | 2 => .secondRead (headBit f t)
  | 3 => .empty
  | _ => .idle

def ordinal (t : Nat) := 2*(t/11)+t%11

def expected (w : Tape) (t : Nat) : Token :=
  if t%11<2 then
    match (source w (ordinal t)).tape.head? with
    | some b => if t%11=0 then .firstRead b else .secondRead b
    | none => .empty
  else .idle

def signal (w : Tape) := line (install.row w)
def sounds (f : Signal) := ∃t,four f t=true

variable {n k t i : Nat} {w : Tape} {f : Signal}

theorem start_date (n : Nat) : 93+close n=lastStart n := by
  unfold close block lastStart Scan.Early.endAt amount;omega

theorem regular_order (t : Nat) : phaseGate ((93+t)%11)=order t := by
  unfold phaseGate order
  repeat' split
  all_goals omega

theorem dry_gate (l : t<close n) : gate (signal (finite n)) t=order t := by
  have h : ∀u,signal (finite n) u=line (dry n) (93+u) := by
    intro u;rw [signal,warm_dry,line,line,column,column,run_add]
  rw [(translate h _).1,(dry_regular (by rw [←start_date];omega)).1,regular_order]

theorem wet_gate (h : k≤n) (t : Nat) : gate (signal (extra n k)) t=order t := by
  have b : ∀u,signal (extra n k) u=line (wet n k) (93+u) := by
    intro u;rw [signal,warm_wet h,line,line,column,column,run_add]
  rw [(translate b _).1,((marker h).clock _).1,regular_order]

theorem empty_gate (n : Nat) : gate (signal (finite n)) (close n)=3 := by
  have a : ∀u,signal (finite n) u=line (dry n) (93+u) := by
    intro u;rw [signal,warm_dry,line,line,column,column,run_add]
  rw [(translate a _).1,start_date,end_window]

theorem onset (n : Nat) : first (signal (finite n)) (close n+7) := by
  have a : ∀u,signal (finite n) u=line (dry n) (93+u) := by
    intro u;rw [signal,warm_dry,line,line,column,column,run_add]
  refine ⟨(ringing _ _).mp (empty_gate n),?_⟩
  intro t l
  rw [(translate a _).2]
  exact (dry_first n).2 _ (by rw [←start_date];omega)

theorem forever (h : k≤n) : quiet (signal (extra n k)) := by
  have a : ∀u,signal (extra n k) u=line (wet n k) (93+u) := by
    intro u;rw [signal,warm_wet h,line,line,column,column,run_add]
  intro t
  rw [(translate a _).2]
  exact (marker h).silent _

theorem ordinal_date (l : t%11<2) : elapsed (ordinal t)=t := by
  unfold elapsed ordinal;omega

theorem readout (a : gate f t=order t)
    (b : t%11<2 → (source w (ordinal t)).tape.head?=some (headBit f t)) :
    receive f t=expected w t := by
  rw [receive,a,order,expected]
  by_cases l : t%11<2
  · rw [if_pos l,b l]
    rcases show t%11=0 ∨ t%11=1 by omega with e|e <;> rw [e] <;> rfl
  rw [if_neg l,if_neg (by omega),if_neg (by omega)]

theorem head (a : run (install.row w) 4=board.row w) (b : Command w i)
    (l : ¬CTS.halted (source w i)) :
    (source w i).tape.head?=some (headBit (signal w) (elapsed i)) := by
  rw [head_at,signal,line,column,Nat.add_comm,run_add,a]
  exact b.check.1 l

theorem finite_trace (l : t≤close n) :
    receive (signal (finite n)) t=expected (finite n) t := by
  by_cases e : t=close n
  · rw [e,receive,empty_gate,expected,if_pos (by unfold close;omega),
      show ordinal (close n)=8*block n by unfold ordinal close;omega,terminal];rfl
  apply readout (dry_gate (by omega))
  intro u
  have a : ordinal t<8*block n := by unfold close at *;unfold ordinal;omega
  have g : run (install.row (finite n)) 4=board.row (finite n) := by
    rw [warm_dry,prepared_dry,←run_add]
  have b := head g (finite_command (Nat.le_of_lt a)) (finite_live a)
  rwa [ordinal_date u] at b

theorem live_trace (h : k≤n) (t : Nat) :
    receive (signal (extra n k)) t=expected (extra n k) t := by
  apply readout (wet_gate h t)
  intro u
  have g : run (install.row (extra n k)) 4=board.row (extra n k) := by
    rw [warm_wet h,prepared_wet h,←run_add]
  have b := head g (extra_command h (ordinal t)) (extra_live _ _ _)
  rwa [ordinal_date u] at b

private theorem observed_stop {w : Tape} {i : Nat} (h : CTS.halted (source w i)) :
    Halts CTS.next CTS.halted (CTS.initial program w) := ⟨i,h⟩

theorem verdict (h : k≤n) :
    (Halts CTS.next CTS.halted (CTS.initial program (finite n)) ↔ sounds (signal (finite n))) ∧
    (Halts CTS.next CTS.halted (CTS.initial program (extra n k)) ↔ sounds (signal (extra n k))) := by
  constructor
  · exact iff_of_true (observed_stop (w:=finite n) (i:=8*block n) (finite_result n).2.2.2.1)
      ⟨close n+7,(onset n).1⟩
  refine iff_of_false ?_ ?_
  · rintro ⟨i,p⟩;exact extra_live n k i p
  rintro ⟨t,p⟩
  rw [forever h t] at p
  contradiction

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
