import Rule30.LampStopQuintRun
import Rule30.HiddenTileRelayPulse

/-!
The same checkerboard and blank exteriors suffice for every finite
program. An exact one-cell branch is available at any action boundary.
Two of the canonical states differ only at that site.
-/
namespace Rule30.LampStop.Quint
open HiddenTile.Restart (Past)
open HiddenTile.Relay (put)
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxHeartbeats 1100000

variable {x y : Row} {j k : Int} {u v : List Act} {s : State} {b : Bool}

private theorem under (h : Past y k) (l : k≤j-3) (w : Word) :
    Past (plant j w y) (k-40) := by
  intro i e
  rw [plant,if_pos (by omega)]
  exact h.underneath (j:=j-3) l _ _ i e

private theorem western (j : Int) (v : List Act) : Past (stock j v) (j-13-132*↑v.length) := by
  induction v generalizing j with
  | nil => exact fun _ _ => rfl
  | cons a v ih =>
    rw [stock,bundle,List.length_cons,
      show j-13-132*↑(v.length+1:Nat)=j-12-13-132*↑v.length-40-40-40 by omega]
    apply under _ (by omega)
    apply under _ (by omega)
    apply under _ (by omega)
    intro i e
    rw [face,if_pos (by omega)]
    exact ih (j-12) i e

theorem exterior (j : Int) (v : List Act) (s : State) :
    Past (board j v s) (j-13-132*↑v.length) ∧
    (∀i,j<i → board j v s i=false) ∧
    ∀r i,i<j-13 → board j v s i=board j v r i := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [board,face,if_pos (by omega)]
    exact western j v i l
  · intro i l
    rw [board,face,if_neg (by omega),if_neg (by omega)]
  intro r i l
  rw [board,board,face,face,if_pos l,if_pos l]

def branch (b : Bool) : State := if b then 1 else 3

theorem literal (h : Fits x j (board j v (branch b))) : x (j-4)=b := by
  have z := physical h 9 (by decide)
  rw [show j-13+↑(9:Nat)=j-4 by omega] at z
  exact z.trans (by cases b <;> rfl)

theorem steer (h : Fits x j (board j v (branch b))) (d : Bool) :
    Fits (put x (j-4) d) j (board j v (branch d)) := by
  intro i l
  rw [put,h _ l]
  by_cases p : i<j-13
  · rw [if_neg (by omega)]
    exact (exterior _ _ _).2.2 _ _ p
  rw [board,board,face,face,if_neg p,if_neg p,if_pos l,if_pos l]
  have q : ∀b d, ∀n : Fin 14,
      (if n.val=9 then d else (initial (branch b)).bits.testBit n.val)=
        (initial (branch d)).bits.testBit n.val := by decide +kernel
  simp only [show (i=j-4)=((i-(j-13)).toNat=9) by apply propext;omega]
  exact q b d ⟨(i-(j-13)).toNat,by omega⟩

def replace (x : Row) (u : List Act) (j : Int) (d : Bool) :=
  put (run x (30*u.length)) (j-12*↑u.length-4) d

theorem selected (h : Fits x j (board j (u ++ v) s)) (p : eval u s=branch b) :
    run x (30*u.length) (j-12*↑u.length-4)=b ∧
    ∀d,Fits (replace x u j d) (j-12*↑u.length) (board (j-12*↑u.length) v (branch d)) := by
  have y := run_prefix h
  rw [p] at y
  exact ⟨literal y,fun d => steer y d⟩

theorem report (h : Fits x j (board j (u ++ [.p]) s)) (p : eval u s=branch b) (d : Bool) :
    run (replace x u j d) 30 (j-12*↑u.length-14)=d := by
  have e := (selected h p).2 d
  have z := (read (v:=[.p]) (w:=[]) e).1
  change run (replace x u j d) 30 (j-12*↑u.length-12*↑(1:Nat)-2)=_ at z
  rw [show j-12*↑u.length-12*↑(1:Nat)-2=j-12*↑u.length-14 by omega] at z
  exact z.trans (by cases d <;> rfl)

end Rule30.LampStop.Quint
