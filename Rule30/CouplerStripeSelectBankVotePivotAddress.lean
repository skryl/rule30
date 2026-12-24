import Rule30.CouplerStripeSelectBankVotePivotWrite
import Rule30.CouplerStripeSelectBankVotePivotAdjacent

/-! On every other decision the marker at depth 13
appears. On the intervening decisions both cells of that pair
are blank. Any finite western suffix starting beyond depth 14
preserves this distinction. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {c : Bool}

theorem four (x : Row) (s t : Nat) :
    right x (s+4*t)=right (right (right (right (right x s) t) t) t) t := by
  rw [show s+4*t=s+t+t+t+t by omega,Switch.Register.add,
    Switch.Register.add,Switch.Register.add,Switch.Register.add]

theorem dates (n : Nat) : 65536*(2*(n+1))=65536*(2*n)+4*32768 :=
  (congrArg (fun z : Nat => 65536*z) (Nat.mul_succ 2 n)).trans (Nat.mul_add 65536 (2*n) 2)

theorem pair (h : State x false c) (n : Nat) :
    right x (65536*(2*n)) (-14)=x (-14) := by
  induction n with
  | zero => rw [Nat.mul_zero,Switch.Register.start]
  | succ n ih =>
    have y := (congrArg (right x) (dates n)).trans (four x (65536*(2*n)) 32768)
    exact (congrArg (fun z : Row => z (-14)) y).trans ((adjacent (visit h (2*n))).trans ih)

theorem nearAt (h : State x false c) : Depth.Scan x true 7 true ↔ c=true := by
  constructor
  · intro y
    exact h.payload.symm.trans y.address.mark
  intro y
  refine Triple.depth (ready h) ⟨by decide,h.payload.trans y,?_,by intro l;omega⟩
  intro i l u
  change -13<i at l
  exact (common h plain _ (by omega)).trans (Depth.origin _ _ u)

theorem near (h : State x false c) (n : Nat) :
    Depth.Scan (right x (ask n)) true 7 true ↔
      Depth.data (right x (turn n+9)) 6=false := by
  rw [nearAt (atAsk h n),(history h n).written]
  simp

theorem even (h : State x false false) (n : Nat) :
    Depth.Scan (right x (ask (2*n))) true 7 true := by
  rw [near h,(history h _).written,Depth.bit,Depth.odd,decide_eq_false (by omega)]
  rfl

theorem empty (h : State x false false) (e : x (-14)=false) :
    ∀i : Int,-14≤i → i<0 → x i=false := by
  intro i l u
  by_cases v : -12≤i
  · exact (common h plain _ v).trans (Depth.origin _ _ u)
  obtain rfl|rfl : i= -14 ∨ i= -13 := by omega
  · exact e
  exact h.payload

theorem odd (h : State x false false) (e : x (-14)=false) (n : Nat) :
    ∀i : Int,-14≤i → i<0 → right x (ask (2*n+1)) i=false := by
  have r := atAsk h (2*n+1)
  have j := pair h (n+1)
  have t : 65536*(2*(n+1))=ask (2*n+1) :=
    (congrArg (fun z : Nat => 65536*z) (show 2*(n+1)=2*n+1+1 by omega)).trans
      (Nat.mul_succ 65536 (2*n+1))
  have low := (congrArg (fun k : Nat => right x k (-14)) t.symm).trans (j.trans e)
  rw [Depth.bit,Depth.odd,decide_eq_true (by omega)] at r
  exact empty r low

theorem deep {s : Nat} (h : ∃m,Flow.Edge x m) (p : x 0=true) (u : 0<s)
    (e : ∀i : Int,-14≤i → i<0 → right x s i=false) :
    ∃k a,8≤k ∧ Depth.Gap (right x s) k a := by
  obtain ⟨m,y⟩ := h
  have l : m≤0 := by
    by_cases b : 0<m
    · rw [y.2 _ b] at p
      contradiction
    omega
  let n := (2*↑s-m).toNat
  have z : right x s (-↑n)=true := by
    unfold right
    rw [show -↑n+↑s=m-↑s by unfold n;omega]
    exact (Flow.edge y s).1
  obtain ⟨d,r,_,w,g⟩ := Depth.least n (by unfold n;omega) z
  have v : 15≤d := by
    by_cases b : d<15
    · rw [e _ (by omega) (by omega)] at w
      contradiction
    omega
  let k := (d+1)/2
  let a := Depth.odd d
  have f : Depth.spot k a= -↑d := by
    unfold k a Depth.odd Depth.spot
    by_cases b : d%2=1
    · rw [decide_eq_true b];simp only [Bool.toNat_true];omega
    rw [decide_eq_false b];simp only [Bool.toNat_false];omega
  have b : 8≤k := by unfold k;omega
  exact ⟨k,a,b,by omega,by rw [f,w],by rw [f];exact g,by intro l;omega⟩

end Rule30.WriteChain.Select.Bank.Vote.Pivot
