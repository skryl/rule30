import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortLoad

/-! On the original controller the serial observer reaches
a fresh comparison ray at every positive doubled launch.
Every such contact makes the comparison ray flip. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port

theorem topAt (k : Nat) : Top seed (2^(k+1)-1) (rankDepth k) := by
  have l : 0<2^k := Nat.pow_pos (by decide)
  refine ⟨⟨_,l,by rw [Nat.pow_succ];omega,power k⟩,?_⟩
  intro s d u v m
  obtain ⟨i,n,q⟩ := factor s u
  have g : i≤k := by
    by_cases a : i≤k
    · exact a
    have b := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤i by omega)
    have e := Nat.mul_le_mul_left (2^i) (show 1≤2*n+1 by omega)
    rw [Nat.mul_one] at e
    omega
  rw [q] at m
  rw [distinct m (atOdd i n)]
  by_cases p : i=k
  · subst i;exact Nat.le_refl _
  exact Nat.le_of_lt (increase false false (by omega))

theorem each (k : Nat) :
    let d := rankDepth k
    let x := entry seed (2^(k+1))
    Contact seed (2^(k+1)) (lag d) (atDepth d) ∧
      output x (lag d) (atDepth d)=(!wire x (lag d) (atDepth d)) := by
  have g : rankDepth k<depth false false (k+1) := step false false k
  obtain ⟨p,f⟩ := recordRead Launch.original Input.finite (topAt k) (power _) (Nat.le_of_lt g)
  exact ⟨p,by simpa only [decide_eq_true g,Bool.xor_true] using f⟩

theorem table {v : Row} {d e n : Nat} (h : Controller v) (s : Stops v d)
    (b : Top v (n-1) d) (m : Mark (entry v n) e) (a : d≤e) (u x y z : Bool) :
    ∃w : Row,Use.Range.RangeOf v w d 4 ∧ Controller w ∧ Ends w ∧
      Writes w n d (decide (d<e)) u x y z := by
  obtain ⟨_,l,q,_⟩ := b.found
  obtain ⟨w,g,p⟩ := load v n d u x y z
  obtain ⟨c,f,j,r,v,t⟩ := sameControl g h s (by omega) m a
  have d0 : decide (d<j)=decide (d<e) := by simp [t]
  rw [← d0]
  exact ⟨w,g,c,f,action c f (sameTop g (finite h s) b) r v p⟩

theorem seedTable (i : Nat) (u x y z : Bool) :
    let d := rankDepth i
    ∃w : Row,Use.Range.RangeOf seed w d 4 ∧ Controller w ∧ Ends w ∧
      Writes w (2^(i+1)) d true u x y z := by
  have g : rankDepth i<depth false false (i+1) := step false false i
  have s : Stops seed (rankDepth i) :=
    fun j l => west false false _ (by unfold atDepth at l;omega)
  have p := table Launch.original s (topAt i) (power _) (Nat.le_of_lt g) u x y z
  rwa [decide_eq_true g] at p

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port
