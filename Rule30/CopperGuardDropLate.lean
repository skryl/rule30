import Rule30.CopperGuardDropResult

/-!
Sharp limitation of the fastest-path test. The successful final
head itself loses that route after eight steps. Its slower causal
path through the Canal still delivers and has a one-cell veto.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Watched (alarm)

theorem pattern {x : Row} {d : Int} (h : Coupler.Panel x d) (t : Nat) (l : t≤8) :
    run x t (d+31-↑t-1)=decide (t=8) := by
  have g : ∀ r : Fin 9, (Packet.evolve Coupler.stock r.val).testBit (29-2*r.val)
      =decide (r.val=8) := by decide +kernel
  have z := h.2.after (m:=30-2*t) t (by omega) (29-2*t) (by omega)
  rw [show d+31-↑t-1=d+1+↑t+↑(29-2*t:Nat) by omega,←z]
  exact g ⟨t,by omega⟩

theorem terminalCut {x : Row} {d : Int} (h : Coupler.Panel x d) :
    Cut x (Copper.flip x (d+31)) (d+31) 8 := by
  let y := Copper.flip x (d+31)
  have e : WestEqual x y (d+31) := fun i l => by rw [show y=Copper.flip x (d+31) from rfl,
    Copper.flip,if_neg (by omega)]
  have a (t : Nat) (l : t≤8) : Arrives x y (d+31) t := by
    induction t with
    | zero => simp [Arrives,y,run,Copper.flip]
    | succ t ih =>
      rw [pass e]
      exact ⟨ih (by omega),by rw [pattern h t (by omega),decide_eq_false (by omega)]⟩
  have b := pattern h 8 (by decide)
  have v : ¬Arrives x y (d+31) 9 := by
    intro w
    have r := ((pass e 8).mp w).2
    rw [b] at r
    contradiction
  refine ⟨a,b,?_,fun t l => drowned e v t l⟩
  exact (preceding e 8 _ (by omega)).symm.trans b

variable (n : Nat)

theorem panelAt :
    Coupler.Panel (row n (T n)) ((socket n).origin-31) := by
  have p : Coupler.Panel _ _ := GuardRetry.fit n (input false)
  have v := (socket n).place
  rw [row,GuardRetry.installed,startRow]
  constructor
  · intro i
    rw [Copper.translate,show (socket n).station+((socket n).origin-31-↑i)=
      (socket n).port-↑i by omega]
    exact p.1 i
  intro i h
  rw [Copper.translate,show (socket n).station+((socket n).origin-31+1+↑i)=
      (socket n).port+1+↑i by omega]
  exact p.2 _ h

theorem slower :
    let x := row n (T n)
    let u := (socket n).origin
    Cut x (Copper.flip x u) u 8 ∧
    alarm.fires (run (initialRow n false) (socket n).due) ∧
    ¬alarm.fires (GuardRetry.edited n false (socket n).due) := by
  have g := terminalCut (panelAt n)
  rw [Int.sub_add_cancel] at g
  exact ⟨g,(GuardRetry.report n).1,GuardRetry.veto n _⟩

end Rule30.Copper.GuardDrop
