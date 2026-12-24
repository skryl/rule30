import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatData

/-! An arbitrary finite list of commands needs only a finite
patch on two blank backgrounds. The cutoff loses exactly those
western cells outside the causal cones of the required traces. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Carrier (ray)

def left (k : Nat) : Int := 58273-2*↑(span*k)

def finite (p : Program) (k : Nat) (q d : Bool) : Row := fun i =>
  if i<left k then false else seed p q d i

theorem supported (p : Program) (k : Nat) (q d : Bool) (j : Int)
    (g : j<left k ∨ 87867<j) : finite p k q d j=false := by
  rw [finite]
  split
  · rfl
  exact east _ _ _ _ (by omega)

theorem trace {c e : Trace} {u : Nat} (h : ∀t : Nat,t<u → c t=e t)
    (k t : Nat) (g : k+2*t<2*u) : (iter c k t).2=(iter e k t).2 := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    rcases k with _|_|k
    · exact congrArg Prod.snd (h t (by omega))
    · exact congrArg Prod.fst (h t (by omega))
    change localRule (iter c k (t+1)).2 (iter c (k+1) t).2 (iter c k t).2=
      localRule (iter e k (t+1)).2 (iter e (k+1) t).2 (iter e k t).2
    rw [ih _ (by omega) _ (by omega),ih _ (by omega) _ (by omega),
      ih _ (by omega) _ (by omega)]

theorem determined {p f : Program} {k : Nat} (a : ∀n : Nat,n<k → p n=f n) (q d : Bool) :
    finite p k q d=finite f k q d := by
  have b (t : Nat) (l : t<span*k) : signal p t=signal f t := by
    have h : t/span<k := (Nat.div_lt_iff_lt_mul positive).mpr (by rwa [Nat.mul_comm])
    rw [signal,signal,a _ h]
  funext j
  simp only [finite,seed,initial]
  split
  · rfl
  rename_i g
  split
  · split
    · unfold left at g
      exact trace b _ _ (by omega)
    rfl
  rfl

theorem inside (p : Program) (k : Nat) (q d : Bool) (t : Nat) (i : Int)
    (l : left k+2*↑t≤i) : ray (finite p k q d) t i=ray (seed p q d) t i := by
  induction t generalizing i with
  | zero => simp [ray,Rule30.run,finite,show ¬i<left k by omega]
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem works (p : Program) (k : Nat) (q d : Bool) :
    loaded (finite p k q d) q ∧ deposit (finite p k q d) d ∧ plays (finite p k q d) p k := by
  have m (i : Int) (l : 58273≤i) : finite p k q d i=seed p q d i := by
    rw [finite,if_neg (by unfold left;omega)]
  obtain ⟨a,b,c⟩ := placed p q d
  refine ⟨fun i u v => (m _ u).trans (a _ u v),
    ⟨fun i u v => (m _ (by omega)).trans (b _ u v),(m _ (by decide)).trans c⟩,?_⟩
  intro t l
  rw [port,inside _ _ _ _ _ _ (by unfold left;omega),inside _ _ _ _ _ _ (by unfold left;omega)]
  exact generated p q d t

theorem execute (p : Program) (k : Nat) (q d : Bool) (n : Nat) (l : n<k) :
    Visit (finite p k q d) p q n := visit (works p k q d).1 (works p k q d).2.2 l

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
