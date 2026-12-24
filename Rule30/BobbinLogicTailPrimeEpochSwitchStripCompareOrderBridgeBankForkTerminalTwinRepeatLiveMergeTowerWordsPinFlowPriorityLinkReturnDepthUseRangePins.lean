import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangeWrite

/-! Across a family that varies n literal data cells, any
fixed schedule of observations of those n right-going paths
hits each n-bit tuple exactly once. This is a property of
the entire family, not an instruction to set a cell mid-run. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range

def setBit (x : Row) (j : Int) (v : Bool) : Row := fun i => if i=j then v else x i

def RangeOf (x z : Row) (d n : Nat) :=
  ∀i : Int,i<atDepth (d+n) ∨ atDepth d≤i → z i=x i

def Shows (z : Row) (d n : Nat) (time : Nat → Nat) (v : Nat → Bool) :=
  ∀i : Nat,i<n → cell z (time i) (d+i+1)=v i

theorem single (z : Row) (j : Int) (v : Bool) : Match (setBit z j v) z j := by
  intro i l;rw [setBit,if_neg (by omega)]

theorem either (z : Row) (t d : Nat) (v : Bool) :
    ∃b : Bool,cell (setBit z (atDepth d) b) t d=v := by
  have h (b : Bool) : cell (setBit z (atDepth d) b) t d=
      (cell z t d ^^ (b ^^ z (atDepth d))) := by
    rw [cell,cell,edge (single z (atDepth d) b),setBit,if_pos rfl]
  by_cases p : cell (setBit z (atDepth d) false) t d=v
  · exact ⟨false,p⟩
  refine ⟨true,?_⟩
  rw [h] at p ⊢
  have f : ∀a b c : Bool,¬(a ^^ (false ^^ b))=c → (a ^^ (true ^^ b))=c := by decide
  exact f _ _ _ p

theorem above (z : Row) (b : Bool) (t d e : Nat) (l : d<e) :
    cell (setBit z (atDepth e) b) t d=cell z t d :=
  carried (single _ _ _) t (atDepth d) (by unfold atDepth;omega)

theorem all (z : Row) (d n : Nat) (time : Nat → Nat) (v : Nat → Bool) :
    ∃w : Row,RangeOf z w d n ∧ Shows w d n time v := by
  induction n with
  | zero => exact ⟨z,fun _ _ => rfl,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨w,g,a⟩ := ih
    obtain ⟨b,f⟩ := either w (time n) (d+n+1) (v n)
    refine ⟨setBit w (atDepth (d+n+1)) b,?_,?_⟩
    · intro i l
      unfold atDepth at l
      rw [setBit,if_neg (by unfold atDepth;omega)]
      exact g _ (by unfold atDepth;omega)
    intro i l
    by_cases e : i=n
    · subst i;exact f
    rw [above _ _ _ _ _ (by omega),a i (by omega)]

theorem recover {x y : Row} {j : Int} {t : Nat} (h : Match x y j)
    (f : Bridge.east x t j=Bridge.east y t j) : x j=y j := by
  have r := edge h t
  rw [f] at r
  have a : ∀b c d : Bool,b=(b ^^ (c ^^ d)) → c=d := by decide
  exact a _ _ _ r

variable {z x y : Row} {d n : Nat} {time : Nat → Nat} {v : Nat → Bool}

theorem unique (a : RangeOf z x d n) (b : RangeOf z y d n)
    (f : Shows x d n time v) (g : Shows y d n time v) : x=y := by
  have h (m : Nat) (l : m≤n) : Match x y (atDepth (d+m+1)) := by
    induction m with
    | zero =>
      intro i r
      have q : atDepth d≤i := by unfold atDepth at *;omega
      exact (a i (Or.inr q)).trans (b i (Or.inr q)).symm
    | succ m ih =>
      have p := ih (by omega)
      intro i r
      by_cases e : i=atDepth (d+m+1)
      · subst i
        exact recover p ((f m l).trans (g m l).symm)
      exact p i (by unfold atDepth at *;omega)
  funext i
  by_cases l : i<atDepth (d+n)
  · exact (a i (Or.inl l)).trans (b i (Or.inl l)).symm
  exact h n (Nat.le_refl n) _ (by unfold atDepth at *;omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range
