import Rule30.BobbinLogicReturnCyclerTwinStreamPins

/-! A quartic upper bound on the complete input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def allowance (e : Tape) (m : Nat) := 30*(m+1)^3+30*(e.length+23)

theorem room (e : Tape) {n m : Nat} {u : Tape} (a : n≤m) (b : u.length≤e.length+23) :
    (Drift.deposit n u).length≤allowance e m := by
  have h := Drift.deposit_size n u
  have j := Nat.pow_le_pow_left (show (n+1)/2≤m+1 by omega) 3
  unfold allowance
  rw [Drift.price] at h
  split at h <;> omega

theorem pinRoom (e : Tape) {n m : Nat} (a : n≤m) {f : Bool → Tape}
    (h : ∀b, (f b).length≤23) (b : Bool) :
    (pin n f b).length≤10*allowance e m := by
  have j (d) : (Drift.deposit n (f d)).length≤allowance e m :=
    room e a (Nat.le_trans (h d) (by omega))
  rw [pin,List.length_append,Energy.size,pad,List.length_replicate]
  have i := j b
  have k := j (!b)
  change _+0+_≤_
  omega

theorem piecesRoom (e : Tape) {n m : Nat} (w : Word) (a : n+5*w.length≤m) :
    (pieces e n w).length≤(20*w.length+5)*allowance e m := by
  induction w generalizing n with
  | nil =>
    rw [pieces,Energy.size,List.length_nil]
    have i := room e (show n≤m by omega) (u:=e) (by omega)
    change _+0≤5*_
    omega
  | cons b w ih =>
    rw [List.length_cons] at a
    have j := ih (n:=n+5) (by omega)
    have c : n≤m := by omega
    have f := pinRoom e c (f:=firstField) (by decide) b
    have g := pinRoom e c (f:=lastField) (by decide) b
    rw [pieces,List.length_append,List.length_append,List.length_cons,
      show 20*(w.length+1)+5=20*w.length+5+20 by omega,Nat.add_mul]
    omega

theorem quartic (e : Tape) (v w : Word) :
    (install e v w).length≤5*v.length+(20*w.length+5)*allowance e (5*w.length) := by
  rw [install,List.length_append,Energy.size,bank,List.length_map]
  have j := piecesRoom e (n:=0) (m:=5*w.length) w (by omega)
  change _+0+_≤_
  omega

theorem widthPieces (e : Tape) (v w : Word) (l : v.length=w.length) (n : Nat) :
    (pieces e n v).length=(pieces e n w).length := by
  induction v generalizing n w with
  | nil =>
    have i := List.length_eq_zero_iff.mp l.symm
    rw [i]
  | cons a v ih =>
    cases w with
    | nil => simp at l
    | cons b w =>
      rw [pieces,pieces,List.length_append,List.length_append,
        List.length_append,List.length_append,samePin _ _ a,samePin _ _ b,
        samePin _ lastField a,samePin _ lastField b,ih w (Nat.succ.inj l)]

theorem width (e : Tape) (r v w : Word) (l : v.length=w.length) :
    (install e r v).length=(install e r w).length := by
  rw [install,install,List.length_append,List.length_append,widthPieces e v w l]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
