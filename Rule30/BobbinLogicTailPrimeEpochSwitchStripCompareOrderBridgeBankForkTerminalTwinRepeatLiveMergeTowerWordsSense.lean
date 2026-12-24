import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsUpdate

/-! For any chosen lower rank and any finite number of
additional higher data bits, the transition can distinguish
that one lower rank with all the other sampled bits fixed. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word Table parity each)

def fill (n : Nat) (w z : Word) : Word := fun i => if i<n then w i else z i

structure Trial (x : Row) (p m n j d : Nat) (z : Word) (s t : Nat) : Prop where
  old : get x p s n=z n
  flipped : get x p s j≠get x p t j
  same : ∀i : Nat,i<m → i≠j → get x p s i=get x p t i
  high : ∀i : Nat,n≤i → i<m → get x p s i=z i
  result : get x p (s+d) n≠get x p (t+d) n

variable {x : Row} {p s n m j d : Nat}

theorem sweepWord (h : Base x p) (g : age x p m≤s) (w : Word) :
    ∃k : Nat,s+p*k<s+width p m ∧ ∀i : Nat,i<m → get x p (s+p*k) i=w i := by
  obtain ⟨k,e⟩ := offset x p s w m
  refine ⟨k,?_⟩
  rw [←e]
  exact ⟨bound x p s w m h.pos,assigned h g w⟩

theorem compare (h : Base x p) (g : age x p m≤s) (l : j<n) (r : n<m)
    (v : parity n (action x p s n d)=true) (z : Word) :
    ∃i k : Nat,s+p*i<s+width p m ∧ s+p*k<s+width p m ∧
      Trial x p m n j d z (s+p*i) (s+p*k) := by
  obtain ⟨u,w,a,b,c⟩ := each _ _ v j l
  obtain ⟨i,f,y⟩ := sweepWord h g (fill n u z)
  obtain ⟨k,o,q⟩ := sweepWord h g (fill n w z)
  have first (t : Nat) (d : t<n) : get x p (s+p*i) t=u t :=
    (y _ (by omega)).trans (if_pos d)
  have second (t : Nat) (d : t<n) : get x p (s+p*k) t=w t :=
    (q _ (by omega)).trans (if_pos d)
  have old : get x p (s+p*i) n=z n := (y n r).trans (if_neg (Nat.lt_irrefl _))
  have other : get x p (s+p*k) n=z n := (q n r).trans (if_neg (Nat.lt_irrefl _))
  refine ⟨i,k,f,o,old,?_,?_,?_,?_⟩
  · rw [first _ l,second _ l]
    exact b
  · intro t v g
    rw [y _ v,q _ v,fill,fill]
    split
    · exact a _ (by assumption) g
    rfl
  · intro t v f
    exact (y _ f).trans (if_neg (Nat.not_lt_of_ge v))
  have u := Nat.le_trans (mature h (Nat.le_of_lt r)) g
  have left := actual h u d i _ first
  have right := actual h u d k _ second
  intro e
  exact c (left.symm.trans (by rw [old,e,←other];exact right))

theorem block (h : Base x p) (g : age x p m≤s) (l : j<n) (r : n<m) (z : Word) :
    ∃i k : Nat,s+p*i<s+width p m ∧ s+p*k<s+width p m ∧
      Trial x p m n j p z (s+p*i) (s+p*k) :=
  compare h g l r (odd h (Nat.le_trans (mature h (Nat.le_of_lt r)) g)) z

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
