import Rule30.TrackPairReadFour

/-! An arithmetic address at every ordinary tick. One binary wire
to the four-state monitor. The address function is external. -/
namespace Rule30.TrackPairRead.Four
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open State
set_option Elab.async false
set_option maxHeartbeats 2000000

def stride (p : CTS.Program) := (panel p).P
def fixed (p : CTS.Program) (b : Bool) := if b then Queue.stop p else Queue.stop p+1

def path (p : CTS.Program) (t : Nat) : Int :=
  let u := (t+3)/stride p
  let j := (t+3)%stride p
  if j=3 then Wide.position p u else fixed p (word (u%3) false j)+t

def sample (p : CTS.Program) (x : Row) (t : Nat) := run x t (path p t)
def rings (p : CTS.Program) (x : Row) := hit armed (sample p x)

theorem enough (p : CTS.Program) : 9≤stride p := by
  have u := (panel p).e.active
  change 9≤(panel p).e.period*2^4
  omega

theorem edge (p : CTS.Program) (w : Word) (b : Bool) (t : Nat) :
    run ((Queue.code p).row w) t (fixed p b+t)=b := by
  have h : ∀i>Queue.stop p,((Queue.code p).row w) i=false := by
    intro i e
    rw [Queue.encoded]
    exact Queue.outside p w i (.inr e)
  have d := Pulse.dark h t
  cases b
  · exact d.2 _ (by unfold fixed;simp;omega)
  change Ruler.frame ((Queue.code p).row w) t (Queue.stop p)=true
  rw [d.1,Queue.encoded,Queue.prepared]
  have v : ∀i>Queue.stop p,(panel p).e.seed i=false := HeadSplit.above _ _
  rw [(Pulse.dark v _).1]
  change HeadSplit.header (Queue.data p).length _ ((Queue.data p).length+1)=true
  rw [HeadSplit.header,if_pos (.inr rfl)]

theorem same (p : CTS.Program) (w : Word) :
    sample p ((Queue.code p).row w)=stream (stride p) (Wide.signal p ((Queue.code p).row w)) := by
  funext t
  simp only [sample,path,stream,full]
  split
  · rename_i e
    have a := Nat.div_add_mod (t+3) (stride p)
    rw [e] at a
    have v : stride p*((t+3)/stride p)=t := by omega
    rw [word,if_pos e,Wide.signal]
    change run _ t _=run _ (stride p*((t+3)/stride p)) _
    rw [v]
  rename_i e
  rw [edge,word,word,if_neg e,if_neg e]

theorem whenHigh (p : CTS.Program) (w : Word) (t : Nat) :
    rings p ((Queue.code p).row w) t=true ↔
      ∃u,t=stride p*u ∧ Serial.fires (Wide.signal p ((Queue.code p).row w)) u=true := by
  rw [rings,same,coincidence _ (enough p)]

theorem onData (p : CTS.Program) (x : Row) (t : Nat) (h : rings p x t=true) :
    run x t (path p t)=true := (Bool.and_eq_true _ _).mp h |>.2

theorem tail (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ rings p ((Queue.code p).row w) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,g⟩
    obtain ⟨u,_,f⟩ := (whenHigh ..).mp g
    have u0 : 0<u := by
      by_cases k : u=0
      · subst u;simp [Serial.fires,Serial.armed] at f
      omega
    rw [Wide.signalCorrect] at f
    exact (Serial.resultAt p w 0).mp ⟨u,u0,f⟩
  intro g
  obtain ⟨u,h,f⟩ := (Serial.resultAt p w cut).mpr g
  have e := enough p
  refine ⟨stride p*u,Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
  rw [whenHigh,Wide.signalCorrect]
  exact ⟨u,rfl,f⟩

open DoubleRelay.Bobbin.Track

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ hit armed (fun u => run x u (path Fixed.source u)) t=true) ↔
      Two.CM.Terminates p c :=
  (tail Fixed.source _ cut).trans ((Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p c)
    (∃t,cut<t ∧ hit armed (fun u => run x u (path Twin.Fixed.program u)) t=true) ↔
      Two.CM.Terminates p c :=
  (tail Twin.Fixed.program _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
      ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

end Rule30.TrackPairRead.Four
