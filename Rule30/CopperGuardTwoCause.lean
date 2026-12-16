import Rule30.CopperGuardTwoSignal
import Rule30.CopperGuardIntervention

/-!
Single-site diagnostics. Earlier vetoes on the generated ray reverse
the raw contact. At contact itself we can also prove the reversal of
the seen alarm, including the entire receiver history before contact.
The ordinary executions in Two.common are never edited.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open Queue.Tower.Sentry.Canal
open Repetition
open Ruler (frame)

theorem period : q.P=16384 ∧
    Queue.data prog=[true,true,false,true,true,false,true,false,false,true] := by
  have f : (27:Nat).log2=4 := by
    have a := (Nat.le_log2 (show (27:Nat)≠0 by decide)).mpr (show 2^4≤27 by decide)
    have b := (Nat.log2_lt (show (27:Nat)≠0 by decide)).mpr (show 27<2^5 by decide)
    omega
  have g : (18:Nat).log2=4 := by
    have a := (Nat.le_log2 (show (18:Nat)≠0 by decide)).mpr (show 2^4≤18 by decide)
    have b := (Nat.log2_lt (show (18:Nat)≠0 by decide)).mpr (show 18<2^5 by decide)
    omega
  have w : Queue.width prog=5 := by
    rw [Queue.width,show Queue.widths prog=[(27:Nat).log2,(18:Nat).log2] from rfl,f,g]
    rfl
  constructor
  · change 2*2^((Queue.data prog).length+2-3)*2^4=16384
    rw [Queue.length,w];rfl
  let load (a : Nat) := List.ofFn fun z : Fin (a*prog.size) =>
    let i : Fin prog.size := ⟨z.val/a%prog.size,Nat.mod_lt _ prog.positive⟩
    (Queue.signals (prog.rules i)).testBit (z.val%a)
  change load (Queue.width prog)=_
  rw [w];rfl

theorem rawReversal (v : Word) (k D t : Nat) (e : t≤Copper.raw prog D) :
    let y := cut k D v
    let T := Copper.raw prog D
    let d := Copper.arrival prog k D
    altered y t (q.tap k) T (d+31)=(!run y T (d+31)) ∧
      ∀ i>d+31, altered y t (q.tap k) T i=run y T i := by
  have h := along (cut k D v) t (q.tap k) _ e
  rw [show q.tap k+↑(Copper.raw prog D)=Copper.arrival prog k D+31 by
    unfold Copper.arrival Copper.port q;omega] at h
  exact ⟨Bool.eq_not_of_ne h.1,h.2⟩

theorem fixedPast {x : Row} {d : Int} {T : Nat} (h : Lower (run x T) d 4)
    (t : Nat) (a : t≤T) :
    run x t (d-41*↑(T+1))=Queue.Tower.Sentry.Canal.clock (4+(t+1)) := by
  have j : Lower (run (run x t) (T-t)) d 4 := by rw [←run_add,Nat.add_sub_of_le a];exact h
  have g := (Coupler.downstream (Copper.rewound j) (t+1)).current
  rwa [show d-41*↑(T-t:Nat)-41*↑(t+1:Nat)=d-41*↑(T+1:Nat) by omega] at g

theorem oppositeContact (u : Row) (r : Int) (T : Nat) :
    run (Copper.plug (Copper.flip u r) r T) T=
      Copper.flip (run (Copper.plug u r T) T) (r+↑T) := by
  have z : Rightmost (Copper.plug (Copper.flip u r) r T) (Copper.plug u r T) r := by
    constructor
    · rw [Copper.plug,Copper.plug,Copper.upper _ _ _ _ _ (Int.le_refl _),
        Copper.upper _ _ _ _ _ (Int.le_refl _)]
      simp [Copper.flip]
    intro j h
    rw [Copper.plug,Copper.plug,Copper.upper _ _ _ _ _ (by omega),
      Copper.upper _ _ _ _ _ (by omega),Copper.flip,if_neg (by omega)]
  funext i
  rcases Int.lt_trichotomy i (r+↑T) with g|g|g
  · rw [Copper.flip,if_neg (by omega),show i=(i-↑T)+↑T by omega]
    exact (Copper.lower _ _ _ T (i-↑T) (by omega : i-↑T<r)).trans
      (Copper.lower _ _ _ T (i-↑T) (by omega : i-↑T<r)).symm
  · subst i
    rw [Copper.flip,if_pos rfl]
    exact Bool.eq_not_of_ne (z.after T).1
  rw [Copper.flip,if_neg (by omega)]
  exact (z.after T).2 i g

theorem reversal (u : Row) (r : Int) (T : Nat) :
    let d := Copper.port r T-41*↑(T+1)
    Failed (altered (Copper.plug u r T) T r) d ↔
      ¬Failed (run (Copper.plug u r T)) d := by
  let d := Copper.port r T-41*↑(T+1)
  let x := Copper.plug u r T
  let y := Copper.plug (Copper.flip u r) r T
  have a : Coupler.Panel (run x T) (Copper.port r T) := (Copper.fit _ _ _).1
  have b : Coupler.Panel (run y T) (Copper.port r T) := (Copper.fit _ _ _).1
  have c : run y T=Copper.flip (run x T) (r+↑T) := oppositeContact u r T
  have g (t : Nat) : altered x T r t d=run y t d := by
    by_cases e : t<T
    · rw [altered,if_pos e]
      exact (fixedPast a.1 t (by omega)).trans (fixedPast b.1 t (by omega)).symm
    rw [altered,if_neg e,←c,←run_add,Nat.add_sub_of_le (by omega)]
  have f : Failed (altered x T r) d ↔ Failed (run y) d := by simp only [Failed,g]
  apply f.trans
  rw [Copper.inTime b (Copper.clean b.1 (Nat.lt_succ_self T)),
    Copper.inTime a (Copper.clean a.1 (Nat.lt_succ_self T)),
    c,show Copper.port r T+31=r+↑T by unfold Copper.port;omega,Copper.flip,if_pos rfl]
  simp

theorem veto (k D : Nat) (v : Word) :
    Failed (altered (cut k D v) (Copper.raw prog D) (q.tap k)) (site k D) ↔
      ¬Failed (run (row k D v)) 0 := by
  rw [row,Copper.centered]
  exact reversal _ _ _

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
