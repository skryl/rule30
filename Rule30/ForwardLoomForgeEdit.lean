import Rule30.ForwardLoomForgeMarker
import Rule30.ForwardLoomForgePins

/-! Each diagnostic changes one cell of a reached ordinary row.
The resulting whole row agrees with another compatible execution. -/
namespace Rule30.ForwardLoom.Forge

def replace (s : Line) (n : Int) (v : Block) : Line :=
  fun j => if j=n then v else s j

def set (x : Row) (p : Int) (b : Bool) : Row := fun j => if j=p then b else x j

variable {s : Line} {k : Nat} {p : Int} {a b : Bool}

private theorem swap (d i : Nat) (c : Int) (v u : Block) (y : Bool)
    (e : c+244-↑d=↑i) (l : i<272) (h : s (↑k-p)=v)
    (f : ∀ j : Fin 272,(clock u d).testBit j.val=
       if j.val=i then y else (clock v d).testBit j.val) :
    set (run (row s) (period*k+d)) (port p+c) y=
      run (row (replace s (↑k-p) u)) (period*k+d) := by
  funext r
  rw [set]
  split
  · subst r
    rw [site _ _ _ _ _ _ e l,replace,if_pos rfl]
    exact (show (clock u d).testBit i=y from by simpa using f ⟨i,l⟩).symm
  rw [orbit,orbit,now,now,lane,lane,replace]
  split
  · rename_i z
    rw [z,h]
    let j := ((r+244-↑(period*k+d:Nat))%272).toNat
    have q : j<272 := by unfold j;omega
    have m : j≠i := by unfold j;unfold period port at *;omega
    have w := f ⟨j,q⟩
    dsimp only at w
    rw [if_neg m] at w
    rw [clock,clock,show (period*k+d)%17=d%17 by unfold period;omega]
    exact w.symm
  rfl

set_option maxRecDepth 3000 in
private theorem inputTable : ∀a b c,∀j : Fin 272,
    (clock (block a c) 0).testBit j.val=
      if j.val=241 then (!c) else (clock (block a b) 0).testBit j.val := by decide +kernel

set_option maxRecDepth 3000 in
private theorem outputTable : ∀j : Fin 272,(clock 4 9).testBit j.val=
    if j.val=235 then false else (clock 3 9).testBit j.val := by decide +kernel

theorem input (h : s (↑k-p)=block a b) (c : Bool) :
    set (run (row s) (period*k)) (port p-3) (!c)=
      run (row (replace s (↑k-p) (block a c))) (period*k) :=
  swap 0 241 (-3) _ _ _ (by decide) (by decide) h (inputTable a b c)

theorem output (h : s (↑k-p)=3) :
    set (run (row s) (period*k+9)) (port p) false=
      run (row (replace s (↑k-p) 4)) (period*k+9) := by
  simpa using swap 9 235 0 _ _ _ (k:=k) (p:=p) (by decide) (by decide) h outputTable

set_option maxRecDepth 3000 in
private theorem rearTable : ∀b c,∀j : Fin 272,
    (clock (relay c) 0).testBit j.val=
      if j.val=177 then (!c) else (clock (relay b) 0).testBit j.val := by decide +kernel

theorem rear (h : s (↑k-p)=relay b) (c : Bool) (m : Nat) :
    set (run (row s) (period*k+17*m)) (port p+(↑(17*m:Nat)-67)) (!c)=
      run (row (replace s (↑k-p) (relay c))) (period*k+17*m) := by
  apply swap _ 177 _ _ _ _ (by omega) (by decide) h
  intro j
  rw [clock,clock,Nat.mul_mod_right]
  exact rearTable b c j

theorem surviving {r : Int} {v : Block}
    (q : ∀u,¬Rings v u) (t : Nat) (j : Int) :
    alarm.fires (atPort (run (row (replace s r v)) t) j) ↔
      ∃n : Nat,∃u,t=period*n+u ∧ ↑n-j≠r ∧ Rings (s (↑n-j)) u := by
  rw [reports]
  apply exists_congr
  intro n
  apply exists_congr
  intro u
  rw [replace]
  split
  · rename_i e;simp [e,q]
  rename_i e
  simp [e]

theorem after (h : s (↑k-p)=3) (t : Nat) (j : Int) :
    alarm.fires (atPort (run (set (run (row s) (period*k+9)) (port p) false) t) j) ↔
      ∃n : Nat,∃u,period*k+9+t=period*n+u ∧ ↑n-j≠↑k-p ∧ Rings (s (↑n-j)) u := by
  rw [output h,←run_add,surviving (by intro u;simp [Rings])]

theorem release (h : s (↑k-p)=3) (d : Nat) :
    let x := set (run (row s) (period*k+9)) (port p) false
    let y := run x (period*d)
    packet y (p+↑d)=[false,true] ∧ ¬alarm.fires (atPort y (p+↑d)) := by
  dsimp only
  have q : (replace s (↑k-p) 4) (↑(k+d:Nat)-(p+↑d))=4 := by
    rw [replace,if_pos (by omega)]
  have z := suppressed (k:=k+d) (p:=p+↑d) (s:=replace s (↑k-p) 4) q
  dsimp only at z
  constructor
  · rw [output h,←run_add,show period*k+9+period*d=period*(k+d)+9 by unfold period;omega]
    exact z.2.2
  rw [after h]
  unfold period
  rintro ⟨n,u,r,e,q⟩
  rcases q with ⟨d,_⟩|⟨d,_⟩ <;> omega

end Rule30.ForwardLoom.Forge
