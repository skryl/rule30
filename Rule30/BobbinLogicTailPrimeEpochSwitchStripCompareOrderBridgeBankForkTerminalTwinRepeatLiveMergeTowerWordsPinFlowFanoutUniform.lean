import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutChoose

/-! A uniform subfamily has exactly the same local triples
across all its receivers in each run, on every selected tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
open Carrier (ray)

def sensor (x y : Row) (t : Nat) (j : Int) (d : Nat) :=
  if d<3 then ray x t (j-↑d) else ray y t (j-↑(d-3:Nat))

structure Uniform (x y : Row) (h pin : Int) (k r m a t : Nat) (f : Nat → Int)
    : Prop extends Run x y h pin k r m a t f where
  same : ∀n i : Nat,i<a → ∀d : Nat,d≤2 →
    let u := t+stride k r m*n
    ray x u (f i-↑d)=ray x t (f 0-↑d) ∧ ray y u (f i-↑d)=ray y t (f 0-↑d)

def depth (k r a : Nat) := scales k r (2^6*a)

variable {x y : Row} {h pin : Int} {s k t r m a : Nat} {f : Nat → Int}

theorem narrow {b : Nat} (p : Run x y h pin k r m b t f) {g : Nat → Nat}
    (z : Subset a b g) : Run x y h pin k r m a t (fun i => f (g i)) := by
  refine ⟨p.gap,?_⟩
  intro n
  obtain ⟨d,q⟩ := p.loop n
  exact ⟨⟨fun i l => d.limits _ (z.into i l),
    fun i j u v => d.disjoint _ _ (z.asc i j u v) (z.into j v),
    fun i l => d.writes _ (z.into i l)⟩,q⟩

theorem uniform (p : Run x y h pin k r m (2^6*a) t f) :
    ∃g : Nat → Int,Uniform x y h pin k r m a t g := by
  obtain ⟨g,z,b⟩ := combineTests 6 a (fun d i => sensor x y t (f i) d)
  have w := narrow p z
  refine ⟨_,w,?_⟩
  intro n i l d e u
  have v := b i 0 l (by omega) d (by omega)
  have q := b i 0 l (by omega) (d+3) (by omega)
  rw [sensor,sensor,if_pos (by omega),if_pos (by omega)] at v
  rw [sensor,sensor,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel] at q
  obtain ⟨c,x1,y1⟩ := w.loop n
  have r : f (g i)<h+↑(extent r m) := (c.limits i l).2
  exact ⟨(x1 _ (by omega)).trans v,(y1 _ (by omega)).trans q⟩

theorem copies (p : Coupled x y h s k) (q : ∀i : Int,i≠pin → x i=y i)
    (r a : Nat) :
    let m := depth k r a
    ∃t : Nat,settle s k r m≤t ∧ t<settle s k r m+window k r m ∧
      ∃f : Nat → Int,Uniform x y h pin k r m a t f := by
  obtain ⟨t,l,b,f,z⟩ := repeatable p q r (2^6*a)
  exact ⟨t,l,b,uniform z⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
