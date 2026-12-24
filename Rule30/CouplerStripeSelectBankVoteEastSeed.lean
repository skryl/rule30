import Rule30.CouplerStripeSelectBankVoteRiseResult

/-! A free binary word sits east of the 32-cell block.
Keeping the entire western half-line blank avoids placing any
permanent upper bound on the growing scans. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Seed (x : Row) (j : Nat) : Prop where
  west : Carrier.Agree 31 x (Depth.base true)
  size : 31≤j
  last : x j=true
  east : ∀i : Int,↑j<i → x i=false

/-- The final high distinguishes input lengths, including trailing zeros. -/
def encode (w : List Bool) : Row := fun i =>
  if i≤31 then Depth.base true i
  else if i=↑w.length+32 then true
  else w[(i-32).toNat]?.getD false

theorem word (w : List Bool) : Seed (encode w) (w.length+32) := by
  refine ⟨fun i l => by rw [encode,if_pos l],by omega,?_,?_⟩
  · rw [encode,if_neg (by omega),if_pos (by omega)]
  intro i l
  rw [encode,if_neg (by omega),if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem read (w : List Bool) (i : Nat) (l : i<w.length) :
    encode w (↑i+32)=w[i] := by
  rw [encode,if_neg (by omega),if_neg (by omega),
    show (↑i+32-32:Int).toNat=i by omega,List.getElem?_eq_getElem l]
  rfl

variable {x : Row} {j b : Nat}

theorem length (h : Seed x j) (g : Seed x b) : j=b := by
  rcases Nat.lt_trichotomy j b with l|e|l
  · exact False.elim (Bool.noConfusion (g.last.symm.trans (h.east _ (by omega))))
  · exact e
  exact False.elim (Bool.noConfusion (h.last.symm.trans (g.east _ (by omega))))

theorem injective {u v : List Bool} (h : encode u=encode v) : u=v := by
  have y := word u
  rw [h] at y
  have z := length y (word v)
  apply List.ext_getElem
  · omega
  intro i p q
  rw [←read u i p,←read v i q,h]

theorem blank (h : Seed x j) (i : Int) (l : i<0) : x i=false :=
  (h.west _ (by omega)).trans (Depth.origin _ _ l)

theorem edge (h : Seed x j) : Flow.Edge x 0 :=
  ⟨(h.west 0 (by decide)).trans (Flow.startEdge true).1,blank h⟩

theorem quiet (h : Seed x j) (t : Nat) (i : Int) (l : ↑j<i) : right x t i=false := by
  induction t generalizing i with
  | zero => rw [Switch.Register.start,h.east _ l]
  | succ t ih =>
    rw [Switch.Register.advance,ih _ l,ih _ (by omega),ih _ (by omega)]
    rfl

theorem beacon (h : Seed x j) : Flow.Beacon x j := by
  intro t
  induction t with
  | zero => rw [Switch.Register.start,h.last]
  | succ t ih =>
    rw [Switch.Register.advance,ih,quiet h _ _ (by omega),quiet h _ _ (by omega)]
    rfl

end Rule30.WriteChain.Select.Bank.Vote.East
