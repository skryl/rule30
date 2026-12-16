import Rule30.TrackLyricBurstEight

/-! Scope check for the one-time interruption. Of all 32 five-letter
latch inputs, the raw replay misses one short queue and stops on two
long queues. The second-letter-zero family excludes all three errors. -/
namespace Rule30.TrackLyric.Burst.Scope
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def input (a b c d e : Bool) := Weave.input [a,b,c,d,e]
def target (a b c d e : Bool) := (line Cycle.program (input a b c d e) 200).length=8

theorem source : ∀a b c d e,target a b c d e ↔ (a || c || e)=false := by
  unfold target
  decide +kernel

def patch (a b c d e : Bool) := Sender.patch (input a b c d e) []
def row (a b c d e : Bool) := install.row (patch a b c d e)

/-- The five observed stopping inputs in track_lyric_burst.py --all. -/
def result (a b c d e : Bool) :=
  if a then b && !d && e else !c && !e && !(b && d)

def Replay := ∀a b c d e,trip (row a b c d e)=result a b c d e

theorem terminal (h : Replay) (a b c d e : Bool) (t : Nat) :
    Interrupt.marker (row a b c d e) t ↔ t=70515 ∧ result a b c d e=true := by
  refine (Burst.terminal (patch a b c d e) t).trans ?_
  exact and_congr Iff.rfl (iff_of_eq (congrArg (· = true) (h a b c d e)))

theorem sixteen (h : Replay) (a c d e : Bool) (t : Nat) :
    Interrupt.marker (row a false c d e) t ↔ t=70515 ∧ target a false c d e := by
  rw [terminal h,source]
  apply and_congr Iff.rfl
  cases a <;> cases c <;> cases d <;> cases e <;> decide

theorem perpetual (h : Replay) (a d e : Bool) :
    (∀k,23≤(line Cycle.program (input a false true d e) k).length) ∧
    ∀t,Penta.Toll.East.StrikeGrid.single (row a false true d e) t ↔ ∃k,t=524288*k+70515 := by
  refine ⟨Cycle.never a false d e,fun t => ?_⟩
  refine (pulse (patch a false true d e) t).trans ?_
  have ht : trip (row a false true d e)=false := by
    rw [h]
    cases a <;> rfl
  apply exists_congr
  exact fun _ => and_iff_left (.inr ht)

/-- The 01010 miss. -/
theorem missed (h : Replay) :
    target false true false true false ∧
    ∀t,¬Interrupt.marker (row false true false true false) t := by
  refine ⟨(source _ _ _ _ _).mpr rfl,fun t => ?_⟩
  rw [terminal h]
  exact fun hi => Bool.false_ne_true hi.2

/-- The 11001 stop occurs on a queue of length 16. -/
theorem premature (h : Replay) :
    (line Cycle.program (input true true false false true) 200).length=16 ∧
    Interrupt.marker (row true true false false true) 70515 := by
  exact ⟨by decide +kernel,(terminal h _ _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩

/-- The 11101 stop is a false alarm even for eventual shortness. -/
theorem spurious (h : Replay) :
    (∀k,23≤(line Cycle.program (input true true true false true) k).length) ∧
    Interrupt.marker (row true true true false true) 70515 :=
  ⟨Cycle.never true true false true,(terminal h _ _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩

end Rule30.TrackLyric.Burst.Scope
