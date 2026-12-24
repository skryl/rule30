import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatSource

/-! A periodic pair of time traces has a spatially periodic
western tail. There are at most 2^(2p) pairs of p-bit words.
All input choices share that tail for a fixed cyclic program. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Plan.Packed (pack pack_bit pack_lt)

def Period (c : Trace) (p : Nat) := ∀t : Nat,c (t+p)=c t

def key (c : Trace) (p : Nat) := pack (fun t => if t<p then (c t).1 else (c (t-p)).2) (2*p)

theorem prior {c : Trace} {p : Nat} (s : Period c p) (k : Nat) : Period (iter c k) p := by
  induction k with
  | zero => exact s
  | succ k ih =>
    intro t
    rw [iter,reverse,reverse,show t+p+1=t+1+p by omega,ih,ih]

theorem exactKey {c d : Trace} {p : Nat} (h : 0<p) (a : Period c p) (b : Period d p)
    (e : key c p=key d p) : c=d := by
  funext t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases g : t<p
    · have l := congrArg (fun v : Nat => v.testBit t) e
      have r := congrArg (fun v : Nat => v.testBit (t+p)) e
      simp [key,pack_bit,g,show t<2*p by omega,show t+p<2*p by omega,show ¬t+p<p by omega] at l r
      exact Prod.ext l r
    have f := ih (t-p) (by omega)
    rw [show t=t-p+p by omega,a,b]
    exact f

theorem backPeriodic {c : Trace} {p : Nat} (h : 0<p) (s : Period c p) :
    ∃u d : Nat,0<d ∧ u+d≤2^(2*p) ∧ ∀n : Nat,u≤n → iter c (n+d)=iter c n := by
  obtain ⟨u,v,l,g,a⟩ := Cascade.duplicate (2^(2*p)) (fun j => key (iter c j) p)
    (fun j => pack_lt _ _)
  have b := exactKey h (prior s u) (prior s v) a
  refine ⟨u,v-u,by omega,by omega,?_⟩
  intro n h
  induction h with
  | refl => rw [show u+(v-u)=v by omega,←b]
  | step h ih =>
    rename_i n
    rw [show n+1+(v-u)=n+(v-u)+1 by omega]
    exact congrArg reverse ih

theorem periodic {p : Program} {k : Nat} (l : 0<k) (a : ∀n : Nat,p (n+k)=p n) :
    ∃u d : Nat,0<d ∧ u+d≤2^(2*(span*k)) ∧
      ∀q : Bool,∀i : Int,i≤58272-↑u →
        initial (signal p) q (i-↑d)=initial (signal p) q i := by
  obtain ⟨u,d,h,b,g⟩ := backPeriodic (Nat.mul_pos positive l) (cyclic a)
  refine ⟨u,d,h,b,?_⟩
  intro q i z
  rw [initial,initial,if_pos (by omega),if_pos (by omega),
    show ((58272:Int)-(i-↑d)).toNat=(58272-i).toNat+d by omega,g _ (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
