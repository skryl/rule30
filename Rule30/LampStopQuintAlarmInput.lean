import Rule30.LampStopQuintAlarm

/-!
The detector extension preserves the checkerboard and blank
exteriors. A one-site change to a generated branch state diverts
the *entire* subsequent all-time alarm law to the edited branch.
-/
namespace Rule30.LampStop.Quint.Alarm
open HiddenTile.Restart (Past)
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter
open Receiver (cap)
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000

def cutoff (d n : Nat) := cap d-28-120*↑n

variable {x : Row} {d : Nat} {c b : Bool} {u v : List Act} {s : State}

private theorem bound (d n : Nat) : cutoff d n ≤ port d n-13 := by
  have q := Receiver.bounded d
  unfold cutoff port
  omega

private theorem under {y : Row} {k j : Int} (h : Past y k) (l : k≤j-3) (w : Word) :
    Past (plant j w y) (k-40) := by
  intro i e
  rw [plant,if_pos (by omega)]
  exact h.underneath (j:=j-3) l _ _ i e

theorem west (d : Nat) (c : Bool) (v : List Act) :
    Past (stock d c v) (cutoff d v.length) := by
  induction v with
  | nil => simpa [cutoff,stock] using Receiver.finite d c
  | cons a v ih =>
    have q := bound d v.length
    have w : port d (v.length+1)-12=port d v.length := by unfold port;omega
    rw [stock,bundle,List.length_cons,
      show cutoff d (v.length+1)=cutoff d v.length-40-40-40 by unfold cutoff;omega]
    apply under _ (by omega)
    apply under _ (by omega)
    apply under _ (by omega)
    intro i e
    rw [face,if_pos (by omega)]
    exact ih i e

theorem exterior (v : List Act) (s : State) (c : Bool) :
    Past (row v s c) (cutoff (time v.length) v.length) ∧
    (∀i,port (time v.length) v.length<i → row v s c i=false) ∧
    ∀r i,i<port (time v.length) v.length-13 → row v s c i=row v r c i := by
  have q := bound (time v.length) v.length
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [row,board,face,if_pos (by omega)]
    exact west _ _ _ _ l
  · intro i l
    rw [row,board,face,if_neg (by omega),if_neg (by omega)]
  intro r i l
  rw [row,row,board,board,face,face,if_pos l,if_pos l]

theorem steer (h : Fits x (port d v.length) (board d c v (branch b))) (e : Bool) :
    x (port d v.length-4)=b ∧
    Fits (put x (port d v.length-4) e) (port d v.length) (board d c v (branch e)) := by
  constructor
  · rw [h _ (by omega),board,face,if_neg (by omega),if_pos (by omega),
      show (port d v.length-4-(port d v.length-13)).toNat=9 by omega]
    cases b <;> rfl
  intro i l
  rw [put,h _ l,board,board,face,face]
  by_cases p : i<port d v.length-13
  · rw [if_neg (by omega),if_pos p,if_pos p]
  rw [if_neg p,if_neg p,if_pos l,if_pos l]
  have q : ∀b e, ∀n : Fin 14,
      (if n.val=9 then e else (initial (branch b)).bits.testBit n.val)=
        (initial (branch e)).bits.testBit n.val := by decide +kernel
  simp only [show (i=port d v.length-4)=((i-(port d v.length-13)).toNat=9) by
    apply propext;omega]
  exact q b e ⟨(i-(port d v.length-13)).toNat,by omega⟩

def edited (u v : List Act) (s : State) (c e : Bool) :=
  put (run (row (u ++ v) s c) (30*u.length)) (port (time (u ++ v).length) v.length-4) e

theorem redirect (u v : List Act) (s : State) (c e : Bool) (p : eval u s=branch b)
    (t : Nat) :
    run (row (u ++ v) s c) (30*u.length) (port (time (u ++ v).length) v.length-4)=b ∧
    (detector.fires (run (edited u v s c e) t) ↔
      t+30*u.length=Dock.date (time (u ++ v).length) ∧ decide (eval v (branch e)=3)=c) := by
  have h : Fits (row (u ++ v) s c) (port (time (u ++ v).length) (u ++ v).length)
      (board (time (u ++ v).length) c (u ++ v) s) := fun _ _ => rfl
  have a := run_prefix h
  rw [p] at a
  have z := steer a e
  exact ⟨z.1,signal z.2 (k:=30*u.length) (by rw [List.length_append];unfold time;omega) t⟩

end Rule30.LampStop.Quint.Alarm
