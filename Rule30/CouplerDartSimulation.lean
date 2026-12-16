import Rule30.CouplerDartTime

/-! A simulation for the Fuse source family with the same stationary
detector on all inputs. The queue relation gives an actual physical parse
and legality of a move on every related row. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Flag (program detected)
open Fuse (input count epoch strobe current payload)
set_option maxRecDepth 4096

variable (n : Nat) (a b : Bool)

open Watched (alarm)

def Rel (s : CTS.Config program) (x : Row) :=
  ∃n a b i, live program (input n a b) i ∧ s=current n a b i ∧
    x=run (start n a b) (Dart.time true n a b i)

theorem readAt {s : CTS.Config program} {x : Row} (h : Rel s x) :
    ∃ n a b i,
      let c := sender n a b
      let y := fun j : Int => x (j + ↑(Dart.time true n a b i))
      Queue.Binary.Loaded c program ∧
      s.phase=Queue.phase program (3*i) ∧ parse c 18 y i s.tape=true ∧
      ((∃ d, Move c Flag.shape y d) ↔ ¬CTS.halted s) := by
  obtain ⟨k,u,v,i,g,rfl,rfl⟩ := h
  obtain ⟨_,p,q⟩ := parseAt k u v i g
  have r : (sender k u v).row (strobe k u v i)=
      fun j => run (start k u v) (Dart.time true k u v i) (j+↑(Dart.time true k u v i)) :=
    funext (physical k u v i)
  rw [r] at p q
  exact ⟨k,u,v,i,table k u v,(Queue.Binary.reaches (c:=sender k u v) rfl g).1,p,q⟩

theorem firing (h : active a b) :
    alarm.fires (run (start n a b) (date n)) ∧
    ∀ t<date n, ¬alarm.fires (run (start n a b) t) := by
  simp only [atZero]
  exact (reported (rig n) a b h).1

theorem forever (t : Nat) : ¬alarm.fires (run (start n true true) t) := by
  rw [atZero]
  exact (silent (rig n)).1 t

def simulation : Simulation (@CTS.next program) CTS.halted alarm where
  Rel := Rel
  finish := by
    rintro _ _ ⟨n,a,b,i,h,rfl,rfl⟩ m
    have p := (Fuse.outcome n a b).1.mp ⟨i,m⟩
    have u := timely n a b i h p
    refine ⟨date n-Dart.time true n a b i,?_⟩
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
    exact (firing n a b p).1
  advance := by
    rintro _ _ ⟨n,a,b,i,h,rfl,rfl⟩ m
    have y : live program (input n a b) (i+1) := by
      intro j l
      rcases Nat.eq_or_lt_of_le (show j≤i by omega) with rfl|g
      · exact m
      exact h _ g
    have u := Dart.rising true n a b i (i+1) (by omega) y
    refine ⟨Dart.time true n a b (i+1)-Dart.time true n a b i,
      by omega,⟨n,a,b,i+1,y,?_,?_⟩,?_⟩
    · rw [Fuse.current,successor]
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
    intro j l z
    rw [←run_add] at z
    by_cases p : active a b
    · have g := timely n a b (i+1) y p
      exact (firing n a b p).2 _ (by omega) z
    obtain ⟨rfl,rfl⟩ := negative p
    exact forever n _ z

theorem begins :
    simulation.Rel (CTS.initial program (input n a b)) (encoding.row (input n a b)) :=
  ⟨n,a,b,0,by intro i l;omega,rfl,by rw [Dart.timeZero,encoded,run]⟩

theorem exactSignal :
    let s := CTS.initial program (input n a b)
    let x := encoding.row (input n a b)
    (alarm.eventually x ↔ Halts CTS.next CTS.halted s) ∧
    (Failed (run x) 0 ↔ Halts CTS.next detected s) ∧
    (Failed (run x) 0 ↔ Halts CTS.next CTS.halted s) ∧
    (Failed (run x) 0 ↔ control n a b) := by
  refine ⟨(simulation.correct (begins n a b)).symm,?_⟩
  dsimp only
  rw [encoded]
  have z := (actual n a b).2
  have y := z.trans (taps n a b)
  obtain ⟨p,q⟩ := Fuse.outcome n a b
  exact ⟨y.trans q.symm,y.trans p.symm,z⟩

end Rule30.Coupler.FixedPair
