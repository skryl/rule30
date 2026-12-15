import Rule30.CompassQueueFlareSwitchCode

/-! The changed bit now controls eventual detection in both directions.
Even on the infinite silent cycle a single diagnostic intervention at
the promotion site would create an alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
open Pulse (Word)
open Relay (tape after)
open Watched.Control.Motion.Vault (Ray.walk)

theorem sample (t n : Nat) (w : Word) :
    run (board t n w) t (Key.tap n)=(Ray.walk (upper w) t).testBit 0 := by
  rw [←value,top,Int.sub_add_cancel]

theorem immediate (w : Word) (h : w.length≤1) :
    Key.Open (run (code.row w) 98) 68 false ∧
    run (code.row w) 98 (Key.tap 68)=(!decide (w=[true])) := by
  rw [direct _ h,sample]
  refine ⟨opening ..,?_⟩
  match w with
  | [] => decide +kernel
  | [b] => cases b <;> decide +kernel
  | _::_::_ => simp at h

theorem short (w : Word) (h : w.length≤1) :
    (rings (code.row w) ↔ w=[true]) ∧
    (rings (Copy.flip (run (code.row w) 98) 913) ↔ w≠[true]) := by
  obtain ⟨g,v⟩ := immediate w h
  have z := Key.exact (begins _) g
  rw [v,Bool.not_eq_false',decide_eq_true_eq] at z
  exact ⟨z,(Key.diagnostic (begins _) g).trans (not_congr z)⟩

theorem hit : first (code.row [true]) 1921 := by
  obtain ⟨g,v⟩ := immediate [true] (by decide)
  rw [show (!decide ([true]=[true]))=false by decide] at v
  have a := Key.sent (begins _) g v
  rw [show 98+3+26*(68+2)=1921 by decide] at a
  exact a

theorem upperAfter (m : Nat) (b : Bool) :
    upper (after m b)=if b then 0xa2d else 0xa07 := by
  rw [←cropped (after m b)]
  cases b
  · rw [show (after m false).take 3=[true,false,true] from rfl];decide +kernel
  rw [show (after m true).take 3=[false,true,false] from rfl];decide +kernel

theorem surface (m : Nat) (b : Bool) :
    run (code.row (tape m b)) (depth m+5) (Key.tap (index (depth m))-1)=b ∧
    run (code.row (tape m b)) (depth m+6) (Key.tap (index (depth m)))=(!b) := by
  rw [run_add,run_add,row,sample,show Key.tap (index (depth m))-1=
    top 6 (index (depth m))+↑(5:Nat) by unfold top;omega,value,upperAfter]
  cases b <;> decide +kernel

theorem verdict (m : Nat) (b : Bool) :
    (rings (code.row (tape m b)) ↔ b=true) ∧
    (rings (Copy.flip (run (code.row (tape m b)) (depth m+6))
      (211+104*↑(depth m))) ↔ b=false) := by
  have h := arrival m b
  have z := Key.exact (begins _) h
  rw [(surface m b).2,Bool.not_eq_false'] at z
  have g := Key.diagnostic (begins _) h
  rw [show Key.tap (index (depth m))=211+104*↑(depth m) by
    rw [(long m).2];unfold Key.tap Key.address gate;omega,z] at g
  exact ⟨z,g.trans (by cases b <;> decide)⟩

theorem sent (m : Nat) : first (code.row (tape m true)) (425+209*depth m) := by
  have h := Key.sent (begins _) (arrival m true) (surface m true).2
  rw [(long m).2] at h
  rw [show 425+209*depth m=depth m+6+3+26*(14+8*depth m+2) by omega]
  exact h

theorem quiet (m : Nat) : ¬rings (code.row (tape m false)) :=
  fun h => Bool.false_ne_true ((verdict m false).1.mp h)

theorem changed (m : Nat) :
    ¬rings (Copy.flip (run (code.row (tape m true)) (depth m+6)) (211+104*↑(depth m))) ∧
    first (Copy.flip (run (code.row (tape m false)) (depth m+6))
      (211+104*↑(depth m))) (419+208*depth m) := by
  refine ⟨fun h => Ne.symm Bool.false_ne_true ((verdict m true).2.mp h),?_⟩
  have a := arrival m false
  have e : Key.tap (index (depth m))=211+104*↑(depth m) := by
    rw [(long m).2];unfold Key.tap Key.address gate;omega
  rw [←e,show 419+208*depth m=3+26*(index (depth m)+2) by rw [(long m).2];omega]
  apply Key.posted (Key.preserved a (fun i hi => by rw [Copy.flip,if_neg (by omega)]))
  rw [Copy.flip,if_pos rfl,(surface ..).2]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
