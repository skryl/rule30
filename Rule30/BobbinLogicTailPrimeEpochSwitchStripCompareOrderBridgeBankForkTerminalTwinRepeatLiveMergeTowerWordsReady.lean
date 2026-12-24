import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsBlank

/-! Phase-load the two distinguishing observations. In the
resulting preparations one ordinary step already holds versus
inverts the assigned target. Only one sampled rank differs.
Unobserved cells between ranks may differ as well. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
open Carrier (ray Agree)
open Rule30.WriteChain.Bank.Degree (Word parity)

variable {x : Row} {p m n j u : Nat}

theorem synchronized (h : Base x p) (v : full x p n u) (r : n≤m) :
    parity n (action x p (age x p m+u) n 1)=true := by
  have b := mature h r
  rw [duration,duration] at b
  have g := Nat.le_of_mul_le_mul_left b h.pos
  have f : age x p m+u=age x p n+u+p*(blocks x p m-blocks x p n) := by
    rw [duration,duration,Nat.mul_sub];omega
  rw [f]
  exact aligned h v _

theorem extract (h : Base x p) (v : full x p n u) (l : j<n) (r : n<m) (z : Word) :
    ∃w y : Word,direct x p m n j z (chosen x p m u w) (chosen x p m u y) := by
  let s := age x p m+u
  have a : age x p m≤s := Nat.le_add_right _ _
  obtain ⟨i,k,f,g,d⟩ := single h a l r (synchronized h v (Nat.le_of_lt r)) z
  have b (t : Nat) (e : s+p*t<s+width p m) :
      s+p*t=chosen x p m u (get x p (s+p*t)) :=
    once h a _ (Nat.le_add_right _ _) e ⟨t,rfl⟩ (fun _ _ => rfl)
  rw [b i f,b k g] at d
  exact ⟨_,_,d⟩

def immediate (x : Row) (p n j u : Nat) :=
  ∀m : Nat,n<m → ∀z : Word,∃w y : Word,
    let a := load x p m u w
    let b := load x p m u y
    let pos := rank x p
    let t : Int := pos n
    Agree (-1) a b ∧
    a (pos j)≠b (pos j) ∧
    (∀i : Nat,i<m → i≠j → a (pos i)=b (pos i)) ∧
    (∀i : Nat,n≤i → i<m → a (pos i)=z i) ∧
    a (t-1)=false ∧ b (t-1)=false ∧ a (t-2)≠b (t-2) ∧ ray a 1 t≠ray b 1 t

theorem ready (h : Base x p) (v : full x p n u) (l : j<n) : immediate x p n j u := by
  intro m r z
  obtain ⟨w,y,g,a,b,c⟩ := extract h v l r z
  have low : Agree (-1) (load x p m u w) (load x p m u y) :=
    fun i f => (west h _ _ _ _ f).trans (west h _ _ _ _ f).symm
  refine ⟨w,y,low,g.flipped,g.same,g.high,a,b,c,?_⟩
  rw [load,load,←Carrier.add,←Carrier.add]
  exact g.result

theorem combined (a b c d : Bool) :
    let x := four a b c d blank
    let y := row a b c d
    ∃u : Nat,u<half ∧ ∀k : Nat,∃n : Nat,k<n ∧
      229338<58287+rank y half n ∧ reaches x n u ∧
      ∀j : Nat,j<n → immediate y half n j u := by
  have h := base a b c d blank
  obtain ⟨u,l,f⟩ := common h
  refine ⟨u,l,?_⟩
  intro k
  obtain ⟨n,v,g⟩ := f (k+1)
  refine ⟨n,v,?_,reach _ _ _ _ _ (by omega) g,fun _ e => ready h g e⟩
  cases n with
  | zero => omega
  | succ n => exact beyond _ _ _ _ _ n

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words
