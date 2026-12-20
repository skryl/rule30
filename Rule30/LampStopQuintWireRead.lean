import Rule30.LampStopQuintWirePort

/-!
Run only the first six cards of Binary to recover the ordinary
register format. The western data for these cards is identical
across all inputs, including a diagnostic single-site edit of
the generated command.
-/
namespace Rule30.LampStop.Quint.Wire
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Binary (word advance)
set_option Elab.async false
set_option maxHeartbeats 2400000

def stage (j : Int) (d : Bool) (s : State) (y : Row) : Nat → Row
  | 0 => face j (advance d s) y
  | m+1 => plant j (word (m+2) d s) (stage (j-4) d s y m)

def tailstock (j : Int) (y : Row) := stage j false 0 y 6
def enter (j : Int) (o : Bool) (y : Row) := shell j false o (tailstock (j-16) y)
def account (b d : Bool) := advance d (kept b)

variable {x y : Row} {j : Int} {b d o : Bool} {s : State} {m k : Nat}

theorem strip (h : Fits x j (stage j d s y m)) :
    Strip x (j-13) 14 (word (m+1) d s).bits := by
  cases m with
  | zero =>
    intro i l
    rw [h _ (by omega),stage]
    exact face_sites _ _ _ i l
  | succ m => rw [stage] at h;exact sites h

theorem fixed (j : Int) (d e : Bool) (s r : State) (y : Row) (m : Nat) (l : m≤5)
    (i : Int) (u : i<j-13) : stage j d s y m i=stage j e r y m i := by
  have z (d : Bool) (s : State) : stage j false 0 y m i=stage j d s y m i := by
    induction m generalizing j i with
    | zero => rw [stage,stage,face,face,if_pos u,if_pos u]
    | succ m ih =>
      rw [stage,stage]
      exact Binary.next (m+1) (by omega) d s j _ _
        (strip (fun _ _ => rfl)) (strip (fun _ _ => rfl)) (fun a w => ih _ (by omega) _ w) i u
  exact (z d s).symm.trans (z e r)

theorem match_west (j : Int) (d : Bool) (s : State) (y : Row) (i : Int) (l : i<j-14) :
    tailstock j y i=stage j d s y 6 i := by
  apply Eq.trans (b:=stage j d 0 y 6 i)
  · rw [tailstock,stage,stage]
    exact Binary.shared (Binary.changes false d) (strip (fun _ _ => rfl))
      (strip (fun _ _ => rfl)) (fixed (j-4) false d 0 0 _ 5 (by decide)) _ l
  rw [stage,stage]
  exact Binary.first d s j _ _ (strip (fun _ _ => rfl)) (strip (fun _ _ => rfl))
    (fixed (j-4) d d 0 s _ 5 (by decide)) i (by omega)

theorem match_pin (j : Int) (d : Bool) (s : State) (y : Row) : stage j d s y 6 (j-14)=d := by
  rw [stage]
  change plant j (Binary.head s) (stage (j-4) d s y 5) (j-14)=d
  rw [←Binary.first d s j _ _ (strip (fun _ _ => rfl)) (strip (fun _ _ => rfl))
    (fixed (j-4) d d 0 s y 5 (by decide)) _ (by omega)]
  exact Binary.contact d (strip (fun _ _ => rfl))

theorem ready (h : Fits x j (port j b d (tailstock j y))) :
    Fits x j (stage j d (kept b) y 6) := by
  intro i l
  by_cases z : i=j-14
  · rw [z,control h,match_pin]
  rw [h _ l,port]
  split
  · rename_i u
    exact match_west _ _ _ _ _ u
  rename_i u
  rw [stage,plant,if_neg (by omega),if_pos l]
  have a : ∀b d, ∀n : Fin 14,
      (pin b d).testBit (n.val+1)=(word 7 d (kept b)).bits.testBit n.val := by decide +kernel
  rw [show (i-(j-14)).toNat=(i-(j-13)).toNat+1 by omega]
  exact a b d ⟨(i-(j-13)).toNat,by omega⟩

theorem through (h : Fits x j (stage j d s y m)) (l : m≤6) :
    Fits (run x (10*m)) (j-4*↑m) (face (j-4*↑m) (advance d s) y) := by
  induction m generalizing x j with
  | zero => simpa [stage,run] using h
  | succ m ih =>
    rw [stage] at h
    have z := step h (Binary.verified _ (by omega) (by omega) _ _)
    rw [Nat.mul_succ,Nat.add_comm,run_add,show j-4*↑(m+1:Nat)=j-4-4*↑m by omega]
    exact ih z (by omega)

theorem consume (h : Fits x j (port j b d (tailstock j y))) :
    Fits (run x 60) (j-24) (face (j-24) (account b d) y) := by
  have z := through (ready h) (by decide)
  rw [show j-4*↑(6:Nat)=j-24 by omega] at z
  exact z

theorem execute (h : Fits x j (face j (branch b) (enter j o y))) :
    run x 42 (j-30)=(b ^^ o) ∧
    Fits (run x 102) (j-40) (face (j-40) (account b (b ^^ o)) y) ∧
    ∀d,Fits (run (put (run x 42) (j-30) d) 60) (j-40) (face (j-40) (account b d) y) := by
  rw [enter] at h
  have a := launch h
  rw [←show j-16-14=j-30 by omega,←show j-16-24=j-40 by omega,show 102=42+60 by decide,run_add]
  exact ⟨control a,consume a,fun d => consume (change a d)⟩

theorem distinct (b d r e : Bool) : account b d=account r e ↔ b=r ∧ d=e := by
  revert b d r e
  decide +kernel

end Rule30.LampStop.Quint.Wire
