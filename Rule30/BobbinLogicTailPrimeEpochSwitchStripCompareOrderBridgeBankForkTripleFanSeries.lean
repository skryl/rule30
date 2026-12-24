import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanContact

/-! One series on the same four finite seeds. Each unbounded
rank has its own physical nonlinear gate. R and S are read
at fixed common dates well before the first remote action. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Phase.Arc (Table firstGate)

def seekAt (n t : Nat) := firstGate base 400 (site n) 4 (lag n) (max (ready n) t) (width n)

def endAt : Nat → Nat
  | 0 => 523
  | n+1 => seekAt n (endAt n)+lag n+1

def send (n : Nat) := seekAt n (endAt n)

def arrive (n : Nat) := send n+lag n

theorem schedule (n t : Nat) :
    let u := seekAt n t
    752≤u ∧ t≤u ∧ u<max (ready n) t+width n ∧
    ∃f g a m : Bool,Table base 400 (site n) 4 (width n) (lag n) u f g a m := by
  obtain ⟨l,c,f,g,a,v⟩ := Phase.Arc.chosen (pair n) (Nat.le_max_left (ready n) t)
  change max (ready n) t≤seekAt n t at l
  have y : 752≤ready n := by unfold ready;omega
  exact ⟨by omega,by omega,c,f,g,a,_,v⟩

theorem ordered (n : Nat) : endAt n≤send n ∧ endAt (n+1)=arrive n+1 ∧
    arrive n<send (n+1) := by
  have h : arrive n+1≤send (n+1) := (schedule _ _).2.1
  exact ⟨(schedule _ _).2.1,rfl,h⟩

theorem series (n : Nat) :
    ∃f g a m : Bool,∃e : Nat,e<96 ∧ ∀r s : Bool,∀k : Nat,
      Gate (layout r s) n (send n+width n*k) e
        (m ^^ (r ^^ s)) (Trio.test f g a r s) := by
  obtain ⟨l,_,_,f,g,a,m,v⟩ := schedule n (endAt n)
  exact ⟨f,g,a,m,_,direct l v⟩

theorem restore (n k : Nat) (r s : Bool) :
    Trio.bit (layout r s) 400 (send n+width n*k)=
      (Trio.bit base 400 (send n) ^^ Trio.bit (layout r s) 400 523) := by
  obtain ⟨l,_,_,f,g,a,m,v⟩ := schedule n (endAt n)
  have y : Trio.bit base 400 (send n)=m := by
    have z := (v false false 0).sender
    simp only [Phase.Arc.rows,Phase.Arc.delay,Carrier.ray,Rule30.run,
      Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.sub_zero,Bool.false_xor,Bool.xor_false] at z
    rw [show Carrier.ray base 0=base by funext j;simp [Carrier.ray,Rule30.run]] at z
    exact z
  have z : Trio.bit (layout r s) 400 523=(s ^^ r) := (launch r s 0).2.2
  rw [y,z,Bool.xor_comm s r]
  exact (v r s k).sender

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
