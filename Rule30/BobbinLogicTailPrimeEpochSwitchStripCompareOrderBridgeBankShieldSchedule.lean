import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldRead

/-! A uniform schedule for a two-way choice. It is built from the
rank, the lower assignment and the time, prior to knowing which
branch will arrive. No higher tap or physical target value is used. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
open Carrier (Agree ray)

def signal (t n : Nat) (w : Nat → Bool) (q : Bool) (i : Nat) :=
  Carrier.sample seed (align t n w q+(delay n+i)) (↑(gate n)-2)

def seek (f g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => if f m=g m then seek f g m else m

def choose (t n : Nat) (w : Nat → Bool) :=
  seek (signal t n w false) (signal t n w true) (period n)

def decision (t n : Nat) (w : Nat → Bool) := signal t n w false (choose t n w)

def visit (t n : Nat) (w : Nat → Bool) (k : Nat) :=
  t+(delay n+choose t n w+period n*k)

def both (t n : Nat) (w : Nat → Bool) :=
  ∀b : Bool,∃x : Row,installed x t n w b

variable {x : Row} {t n i : Nat} {w : Nat → Bool} {q : Bool}

theorem localInput (h : installed x t n w q) (i : Nat) :
    source x (t+(delay n+i)) (gate n)=signal t n w q i := by
  rw [signal,Carrier.sample_eq,sourceRef h (by omega)]
  rfl

theorem actual (h : installed x t n w q) (i k : Nat) :
    source x (t+(delay n+i+period n*k)) (gate n)=signal t n w q i := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero,localInput h]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc (delay n+i),sourceCycle h (by omega)]
    exact ih

private theorem find {f g : Nat → Bool} (m : Nat) (h : ∃i : Nat,i<m ∧ f i≠g i) :
    seek f g m<m ∧ f (seek f g m)≠g (seek f g m) := by
  induction m with
  | zero => obtain ⟨i,b,_⟩ := h;omega
  | succ m ih =>
    rw [seek]
    split
    · rename_i a
      obtain ⟨i,l,b⟩ := h
      have u : i≠m := by rintro rfl;contradiction
      obtain ⟨v,r⟩ := ih ⟨i,by omega,b⟩
      exact ⟨by omega,r⟩
    exact ⟨by omega,by assumption⟩

theorem timely (a : both t n w) :
    choose t n w<period n ∧ signal t n w false (choose t n w)≠signal t n w true (choose t n w) := by
  obtain ⟨x,hx⟩ := a false
  obtain ⟨y,hy⟩ := a true
  apply find
  apply Classical.byContradiction
  intro g
  have e : sameWrites x y t n (delay n) := by
    intro j l
    rw [localInput hx,localInput hy]
    exact Classical.byContradiction (fun u => g ⟨j,l,u⟩)
  have b := (distinguish hx hy (Nat.le_refl _) e).1
  contradiction

theorem op (a : both t n w) (h : installed x t n w q) (k : Nat) :
    source x (visit t n w k) (gate n)=(q ^^ decision t n w) := by
  rw [visit,actual h,decision]
  cases q with
  | false => simp only [Bool.false_xor]
  | true =>
    have z := (timely a).2
    exact (show ∀a b : Bool,a≠b → b=(true ^^ a) by decide) _ _ z

theorem write (a : both t n w) (h : installed x t n w q) (k : Nat) :
    let u := visit t n w k
    let j := gate n
    ray x u (↑j-1)=false ∧ source x u j=(q ^^ decision t n w) ∧
      ray x (u+1) j=(ray x u j ^^ (q ^^ decision t n w)) := by
  have e := op a h k
  dsimp only
  have g : ray x (visit t n w k) (↑(gate n)-1)=false := by
    rw [show (↑(gate n):Int)-1=↑(stop n) by unfold gate;omega]
    exact locked h (by omega)
  refine ⟨g,e,?_⟩
  rw [Carrier.advance,g,localRule,Bool.false_or,Bool.xor_comm,←e]
  rfl

theorem spaced (t n : Nat) (w : Nat → Bool) (k : Nat) :
    visit t n w (k+1)=visit t n w k+period n := by
  rw [visit,visit,Nat.mul_succ]
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
