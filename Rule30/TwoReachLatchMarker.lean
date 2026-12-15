import Rule30.TwoReachLatchOrbit
import Rule30.TwoFiveLatchWatch

/-!
The ten-site detector may be read on every tick on the line
−4−⌊6t/13⌋. No time filtering is necessary. Each simulated step
takes a positive number of ticks and a continuing source step is
silent throughout. The moving line and the unbounded left tape
are separate from the fixed-location, finite-input contract.
-/
namespace Rule30.Two.Reach.Fast.Stream
open Ray (Table State Label)
open Feedback.Five.Latch Feedback.Five.Latch.Marker

variable {m : Nat}

private theorem mark {f : Series} {n : Nat} {u : List Test}
    (e : f.word n=u++[⟨true,false⟩]) :
    seen f.initial (26*((f.word n).length-1)) ↔ f.observed (f.word n).length=true := by
  have p := f.gate e (j:=0) (by decide)
  rw [Nat.add_zero,f.sample e,Series.state] at p
  have z : ∀ s : Feedback.Five.State,
      (Feedback.Five.packet ((Test.mk true false).action s)).testBit 2=
      (Feedback.Five.packet s).testBit 2 := by decide +kernel
  rw [f.last,e,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,
    p,Series.signal,compose]
  change (0=0 ∧ (tape u).action 4=0 ∧ _ ↔
    (Feedback.Five.packet ((Test.mk true false).action ((tape u).action 4))).testBit 2=true)
  rw [z,← Series.state,Series.signal]
  simp

def report (q : Label m) (h : Nat) := 26*(count q h-1)
def beginTick (q : Label m) : Nat → Nat
  | 0 => 0
  | h+1 => 26*count q h

theorem interval (q : Label m) (h : Nat) :
    beginTick q h≤report q h ∧ report q h<beginTick q (h+1) := by
  rw [beginTick,report,count]
  have b := grows q h
  cases h with
  | zero => rw [beginTick];omega
  | succ h =>
    rw [beginTick,count,layout,stages,List.length_append,List.length_append,
      List.length_cons,List.length_nil]
    omega

variable (p : Table m) (s : State m)

private theorem ready (h : Nat) :
    ∃ u, (schedule p s).word h=u++[⟨true,false⟩] := by
  have e : ∃ u, layout s.pc h=u++[⟨true,none⟩] := by
    cases h with
    | zero => exact ⟨_,rfl⟩
    | succ n =>
      rw [layout,stages,← List.append_assoc]
      exact ⟨_,rfl⟩
  obtain ⟨u,g⟩ := e
  simp only [schedule,series,g,List.map_append]
  exact ⟨_,rfl⟩

theorem date (h : Nat) :
    seen (row p s) (report s.pc h) ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  obtain ⟨u,e⟩ := ready p s h
  have z := mark e
  have l : ((schedule p s).word h).length=count s.pc h := by
    simp only [schedule,series,count,List.length_map]
  rw [l] at z
  exact z.trans (stage p s h)

theorem anyTick {t : Nat} (a : seen (row p s) t) :
    t%26=0 ∧ high (row p s) (t/26) := by
  obtain ⟨i,g,_⟩ := ((schedule p s).watch t).mp a
  exact ⟨i,g⟩

theorem bounded (h : Nat) :
    (∃ t, t<beginTick s.pc (h+1) ∧ seen (row p s) t) ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  constructor
  · rintro ⟨t,l,g⟩
    rw [beginTick] at l
    exact (stage p s h).mp (holds _ _ (by omega) (anyTick p s g).2)
  exact fun z => ⟨_,(interval s.pc h).2,(date p s h).mpr z⟩

private theorem stopped_later {i h : Nat} (e : i≤h)
    (g : stopped p (iterateSource (step p) s i)) :
    stopped p (iterateSource (step p) s h) := by
  induction i generalizing s h with
  | zero =>
    change stopped p s at g
    rw [fixed g]
    exact g
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h => exact ih (step p s) (by omega) g

theorem silent (h : Nat) (a : ¬stopped p (iterateSource (step p) s h)) :
    ∀ t, t<beginTick s.pc (h+1) → ¬seen (row p s) t := by
  intro t l g
  obtain ⟨_,e,v⟩ := (bounded p s h).mp ⟨t,l,g⟩
  exact a (stopped_later _ _ e v)

theorem recurring :
    Halts (step p) (stopped p) s ↔ ∀ b, ∃ t, b≤t ∧ seen (row p s) t := by
  constructor
  · rintro ⟨h,g⟩ b
    refine ⟨_,?_,(date p s (h+b)).mpr ⟨h,by omega,g⟩⟩
    have z := grows s.pc (h+b)
    unfold report count
    omega
  intro v
  obtain ⟨_,_,g⟩ := v 0
  exact (halts p s).mpr ⟨_,(anyTick p s g).2⟩

theorem moving :
    Halts (step p) (stopped p) s ↔
      ∃ t : Nat, detector.fires (fun i => run (row p s) t (i-↑(6*t/13))) := by
  constructor
  · intro g
    obtain ⟨t,_,e⟩ := (recurring p s).mp g 0
    exact ⟨t,(Marker.read _ _).mp e⟩
  rintro ⟨t,e⟩
  exact (halts p s).mpr ⟨_,(anyTick p s ((Marker.read _ _).mpr e)).2⟩

end Rule30.Two.Reach.Fast.Stream
