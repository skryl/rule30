import Rule30.LampStopBorrowToggleEnd
import Rule30.LampStopBorrowToggleRead

/-!
Finitely many hold/toggle commands can be installed on a common
checkerboard and blank background. The installer does not compute
the running bit. The infinite construction agrees up to the final
command in every cone that stays inside the supplied prefix.
-/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace Closed
open HiddenTile.Restart (Past Bar)

def strip (d : Deck) (n : Nat) : Nat → Row
  | 0 => rest
  | k+1 => prepare (d n) (strip d (n+1) k)

def seed (f : Program) (s : Bool) (m : Nat) :=
  face (initial s) (strip (tape f) 0 (4*m))

variable {f g : Program} {d : Deck} {x y : Row} {s : Bool} {m n t : Nat}

theorem fixed (d : Deck) (n m : Nat) :
    Past (strip d n m) (-23-96*↑m) := by
  induction m generalizing n with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    have h : Past (face (d n).2 (strip d (n+1) m)) (-23-96*↑m) := by
      intro i l
      rw [face,if_pos (by omega)]
      exact ih (n+1) i l
    intro i l
    rw [strip,prepare,plant,if_pos (by omega)]
    exact h.underneath (j:=1) (by omega) _ _ _ (by omega)

theorem exterior (f : Program) (s : Bool) (m : Nat) :
    Past (seed f s m) (-23-384*↑m) ∧
    (∀i,0<i → seed f s m i=false) ∧
    ∀i,i< -23 → seed f s m i=seed f (!s) m i := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [seed,face,if_pos (by omega)]
    exact fixed (tape f) 0 (4*m) _ (by omega)
  · intro i l
    rw [seed,face,if_neg (by omega),if_neg (by omega)]
  intro i l
  rw [seed,seed,face,face,if_pos l,if_pos l]

theorem finite (h : ∀k,k<m → f k=g k) (s : Bool) : seed f s m=seed g s m := by
  have aux (n a : Nat) (e : n+a=4*m) : strip (tape f) n a=strip (tape g) n a := by
    induction a generalizing n with
    | zero => rfl
    | succ a ih =>
      rw [strip,strip,ih _ (by omega),tape,tape,h (n/4) (by omega)]
  rw [seed,seed,aux 0 (4*m) (by omega)]

theorem one (h : Fits x (face (record f s n) (strip (tape f) n (m+1)))) :
    Fits (run x 24) (face (record f s (n+1)) (strip (tape f) (n+1) m)) := by
  apply step (w:=record f s n) _ (legal f s n)
  intro i l
  rw [h _ l,face]
  split
  · rename_i q
    rw [strip,prepare]
    exact aligned f s n _ _ (face_sites _ (strip (tape f) (n+1) m))
      (face_sites _ (strip (tape f) (n+1) m))
      (fun j g => by rw [face,face,if_pos g,if_pos g]) i q
  · rename_i q
    rw [plant,if_neg q]

theorem reached (h : Fits x (seed f s m)) (n : Nat) (l : n≤4*m) :
    Fits (run x (24*n)) (face (record f s n) (strip (tape f) n (4*m-n))) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    have q := ih (by omega)
    rw [show 4*m-n=4*m-(n+1)+1 by omega] at q
    exact one q

theorem endState (h : Fits x (seed f s m)) :
    Fits (run x (96*m)) (face (record f s (4*m)) rest) := by
  have q := reached h _ (Nat.le_refl _)
  rwa [Nat.sub_self,strip,show 24*(4*m)=96*m by omega] at q

theorem finished (h : Fits x (seed f s m)) :
    Past (run x (96*m)) (-23) ∧ run x (96*m) (-19)=value f s m := by
  constructor
  · intro i l
    rw [endState h _ (by omega),face,if_pos l,rest]
  have q := endState h (-19) (by decide)
  rw [face,if_neg (by decide),if_pos (by decide)] at q
  exact q.trans (raw f s m)

theorem silentWatch (h : Fits x (seed f s m)) (t : Nat) :
    ¬Watch.detector.fires (run x (96*m+t)) := by
  obtain ⟨a,b,e,_⟩ := Watch.previous f s m
  have d : Strip (run x (96*m)) (-23) 24 (pulse a b 3).bits := by
    intro i l
    rw [endState h _ (by omega),e]
    exact face_sites _ _ _ l
  rw [run_add]
  exact silent (finished h).1 d t

theorem silentProbe (h : Fits x (seed f s m)) (t : Nat) :
    ¬Probe.detector.fires (run x (96*m+t)) := by
  rw [run_add]
  intro e
  have a : run (run x (96*m)) t (-36)=true := permanent (finished h).1 t _ (by decide)
  have b : run (run x (96*m)) t (-36)=false := by
    have u := (Probe.fires _).mp e 0
    simpa only [Fin.val_zero,Int.natCast_zero,Int.add_zero,show Probe.marker.testBit 0=false by decide] using u
  exact Bool.false_ne_true (b.symm.trans a)

end Closed
end Rule30.LampStop.Borrow.Toggle
