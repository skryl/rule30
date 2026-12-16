import Rule30.PentaTollEastStrikeGridFifoUniform

/-! A finite spatial decoder for earlier packet bits. In the east-moving
frame, inverting one tick is a triangular recurrence in distance from the
right edge. All old packet bits come from a finite strip of the present
row. The stationary alarm never executes this reconstruction. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Ledger
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 650

def tape (x : Row) (t : Nat) : Nat → Bool := fun j => x (8+t-j)

def undo (v : Nat → Bool) : Nat → Bool
  | 0 => v 0
  | 1 => v 1 ^^ v 0
  | i+2 => v (i+2) ^^ (undo v (i+1) || undo v i)

def wind (v : Nat → Bool) : Nat → Nat → Bool
  | 0 => v
  | n+1 => wind (undo v) n

def old (y : Row) (t s : Nat) (i : Int) :=
  wind (tape y t) (t-s) (8+(s:Int)-i).toNat

def Edge (x : Row) := ∀i,8≤i → x i=decide (i=8)

variable {x y : Row} {t s d : Nat}

theorem moves (h : Edge x) (t : Nat) :
    ∀i,8+(t:Int)≤i → run x t i=decide (i=8+t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    intro i l
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    simp [localRule,show i≠8+t by omega,show i+1≠8+t by omega,show i-1=8+t ↔ i=8+↑(t+1:Nat) by omega]

theorem age (h : Edge x) (g : Edge y) (e : run x t=run y s) : t=s := by
  have a := moves h t
  have b := moves g s
  rw [e] at a
  rcases Nat.lt_trichotomy t s with l|l|l
  · have f := (a (8+s) (by omega)).symm.trans (b _ (by omega))
    simp [show (8:Int)+s≠8+t by omega] at f
  · exact l
  have f := (a (8+t) (by omega)).symm.trans (b _ (by omega))
  simp [show (8:Int)+t≠8+s by omega] at f

theorem back (h : Edge x) (s : Nat) :
    undo (tape (run x (s+1)) (s+1))=tape (run x s) s := by
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 =>
      rw [undo,tape,tape,moves h _ _ (by omega),moves h _ _ (by omega)]
      simp
    | 1 =>
      rw [undo,tape,tape,tape,moves h (s+1) (8+↑(s+1:Nat)-↑(0:Nat)) (by omega),run,Rule30.step,
        moves h s (8+↑(s+1:Nat)-↑(1:Nat)) (by omega),show 8+↑(s+1:Nat)-↑(1:Nat)-1=8+(s:Int)-↑(1:Nat) by omega]
      simp [localRule,show (8:Int)+(↑s+1)-1=8+↑s by omega]
    | i+2 =>
      rw [undo,ih (i+1) (by omega),ih i (by omega),tape,tape,tape,tape,run,Rule30.step,localRule,
        show 8+↑(s+1:Nat)-↑(i+2:Nat)-1=8+(s:Int)-↑(i+2:Nat) by omega,
        show 8+↑(s+1:Nat)-↑(i+2:Nat)+1=8+(s:Int)-i by omega,
        show 8+↑(s+1:Nat)-↑(i+2:Nat)=8+(s:Int)-↑(i+1:Nat) by omega]
      simp

theorem unwind (h : Edge x) (s d : Nat) :
    wind (tape (run x (s+d)) (s+d)) d=tape (run x s) s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,wind,back h,ih]

theorem earlier (h : Edge x) (l : s≤t) (i : Int) (b : i≤8+s) :
    old (run x t) t s i=run x s i := by
  have a := unwind h s (t-s)
  rw [Nat.add_sub_of_le l] at a
  rw [old,a,tape,show (8:Int)+s-↑(8+(s:Int)-i).toNat=i by omega]

theorem undoUses {u v : Nat → Bool} (e : ∀j,j≤d → u j=v j) :
    ∀j,j≤d → undo u j=undo v j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l
    match j with
    | 0 => rw [undo,undo,e 0 (by omega)]
    | 1 => rw [undo,undo,e 0 (by omega),e 1 l]
    | i+2 => rw [undo,undo,e _ l,ih _ (by omega) (by omega),ih i (by omega) (by omega)]

theorem windUses {u v : Nat → Bool} (e : ∀j,j≤d → u j=v j) (n : Nat) :
    ∀j,j≤d → wind u n j=wind v n j := by
  induction n generalizing u v with
  | zero => exact e
  | succ n ih => exact ih (undoUses e)

theorem width (l : s≤t) (i : Int) (b : i≤8+s)
    (e : ∀j,i+(t-s:Nat)≤j → j≤8+t → x j=y j) : old x t s i=old y t s i := by
  apply windUses (d:=(8+(s:Int)-i).toNat) _ _ _ (Nat.le_refl _)
  intro j h
  exact e _ (by omega) (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Ledger
