import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseLocal

/-! The first gate on X and the first unmasked gate on Y
write exactly the values supplied to later epochs. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use

variable {z : Row} {u x y : Bool} (h : Entry z false u x y)
include h

theorem write (n : Nat) :
    let p := 2*n+1
    let r := epoch z 8192 p
    let q := output z n
    (∀s : Nat,s<4 → cell r s 7=true) ∧ cell r 4 7=false ∧
    cell r 4 8=q ∧ cell r 4 9=(x ^^ u) ∧
    cell r 5 9=((x ^^ u) ^^ q) ∧ cell r 5 9=view z (p+1) 9 := by
  obtain ⟨a,b,c⟩ := odd h n
  have r := installed h (2*n+1)
  rw [a,b,c] at r
  obtain ⟨g,f,t,v,s⟩ := firstGate r
  have e := (linked h n).2.1
  rw [c,(gate h n).2.2.2.2] at e
  dsimp only
  rw [(gate h n).2.2.2.2]
  exact ⟨g,f,t,v,s,s.trans e.symm⟩

theorem route (n : Nat) :
    let p := 2*n+1
    let r := epoch z 8192 (p+1)
    let t := delay (output z n)
    (∀s : Nat,s<t → cell r s 8=true) ∧ cell r t 8=false ∧
    cell r t 9=cell (epoch z 8192 p) 5 9 ∧ cell r t 10=view z (p+1) 10 ∧
    cell r (t+1) 10=(view z (p+1) 10 ^^ cell (epoch z 8192 p) 5 9) ∧
    cell r (t+1) 10=view z (p+2) 10 := by
  have w := (write h n).2.2.2.2.2
  have v := (linked h n).2.2
  have r := installed h (2*n+1+1)
  obtain ⟨m,c,_⟩ := even h (n+1)
  rw [show 2*(n+1)=2*n+1+1 by omega] at m c
  rw [m,c] at r
  obtain ⟨a,b,f,g,s⟩ := secondGate r
  dsimp only
  rw [(gate h n).2.2.2.2,w]
  exact ⟨a,b,f,g,s,s.trans v.symm⟩

theorem stagger (n : Nat) :
    let p := 2*n+1
    let q := 2*(n+1)+1
    delay (output z n)+delay (output z (n+1))=4 ∧
    cell (epoch z 8192 p) 4 9=cell (epoch z 8192 q) 4 9 ∧
    cell (epoch z 8192 p) 5 9=(!cell (epoch z 8192 q) 5 9) := by
  obtain ⟨_,_,_,a,b,_⟩ := write h n
  obtain ⟨_,_,_,c,d,_⟩ := write h (n+1)
  dsimp only
  rw [a,b,c,d,alternate h n]
  cases output z n <;> cases x <;> cases u <;> decide

omit h in
theorem generated (n : Nat) :
    let z := program false false
    let p := 2*n+1
    let t := delay (output z n)
    cell (epoch z 8192 p) 4 9=false ∧
    cell (epoch z 8192 p) 5 9=output z n ∧
    cell (epoch z 8192 (p+1)) (t+1) 10=(view z (p+1) 10 ^^ output z n) := by
  obtain ⟨_,_,_,a,b,_⟩ := write original n
  have c := (route original n).2.2.2.2.1
  dsimp only
  rw [a,c,b]
  simp

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use
