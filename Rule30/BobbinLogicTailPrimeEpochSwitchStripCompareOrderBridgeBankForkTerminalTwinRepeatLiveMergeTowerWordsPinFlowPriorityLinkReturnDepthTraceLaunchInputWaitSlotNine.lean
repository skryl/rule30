import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotPass

/-! The level at a depth-eight comparison decides both the
presence of a depth-nine read and whether any deeper read
ever occurs. A preceding depth-seven write supplies the
actual payload, with two independent inputs. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot

variable {z : Row} {s : Nat}

theorem outcome (h : Controller z) (m : Mark (entry z s) 8) :
    (Visit z 9 ↔ comparison (entry z s) 8=true) ∧
    (Ends z → ((∃d : Nat,10≤d ∧ Visit z d) ↔ comparison (entry z s) 8=false)) ∧
    (Visit z 9 → ∀d : Nat,Visit z d → d≤9) := by
  have f : Mark (entry z s) (rankDepth 1) := by rw [eight];exact m
  have q := terminal h f nine
  rw [lowEight,eight] at q
  refine ⟨q.trans (by simp),?_,?_⟩
  · intro a
    have p := passes h a f nine
    rw [lowEight,eight] at p
    exact p
  intro a d v
  have b := notRank nine
  rw [eight] at b
  exact atMost h a b v

variable {u x y : Bool} (h : Use.Entry z false u x y)
include h

theorem path (n : Nat) (a : Use.output z n=true) :
    let r := entry z (2*n+1)
    let w := entry z (2*n+1+1)
    Mark r 7 ∧ comparison r 7=true ∧
    Use.cell r 4 9=(x ^^ u) ∧ Use.cell r 5 9=(!(x ^^ u)) ∧
    w (atDepth 9)=Use.cell r 5 9 ∧ Mark w 8 ∧ comparison w 8=(x ^^ u) := by
  have g := Use.installed h (2*n+1)
  obtain ⟨p,q,b⟩ := Use.odd h n
  rw [p,q,b,← (Use.gate h n).2.2.2.2,a] at g
  have f := Input.data g
  obtain ⟨_,_,_,v,j,t⟩ := Use.write h n
  rw [a] at j
  have w := (Input.route g).2.2.1 f
  have l : Mark (entry z (2*n+1+1)) 8 := by rw [advance];exact w
  refine ⟨marked g,f,v,?_,t.symm,l,?_⟩
  · simpa only [Bool.xor_true] using j
  rw [computed (returnAt (Use.ready h) _) l]
  change Use.Range.read 8 (Use.view z (2*n+1+1) 9)=(x ^^ u)
  rw [← t,j]
  cases x <;> cases u <;> decide

theorem windows (j : Nat) : ∃n : Nat,(n=j ∨ n=j+1) ∧ Use.output z n=true := by
  by_cases b : Use.output z j=true
  · exact ⟨j,Or.inl rfl,b⟩
  exact ⟨j+1,Or.inr rfl,by rw [Use.alternate h,Bool.eq_false_iff.mpr b];rfl⟩

theorem inputs :
    (Visit z 9 ↔ x≠u) ∧ (Ends z → ((∃d : Nat,10≤d ∧ Visit z d) ↔ x=u)) ∧
    (x≠u → ∀d : Nat,Visit z d → d≤9) := by
  obtain ⟨n,_,a⟩ := windows h 0
  obtain ⟨_,_,_,_,_,m,c⟩ := path h n a
  obtain ⟨g,f,p⟩ := outcome (Use.ready h) m
  rw [c] at g f
  have b : Visit z 9 ↔ x≠u := g.trans (by cases x <;> cases u <;> decide)
  exact ⟨b,fun l => (f l).trans (by cases x <;> cases u <;> decide),fun t => p (b.mpr t)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot
