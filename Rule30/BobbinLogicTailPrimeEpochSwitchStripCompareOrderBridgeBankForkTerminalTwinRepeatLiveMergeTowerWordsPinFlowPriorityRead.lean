import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityFlight

/-! A fixed eleven-cell calculation for the final four
steps. The arriving payload is negated at the left input.
The marker is high and the old register bit has returned. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
open Carrier (ray)

def contact (v b : Bool) := Order.shift (tape (4*Fanout.seed v+2+b.toNat)) 2

theorem known : ∀v b : Bool,contact v b (-2)=b ∧ contact v b (-1)=true ∧
    ∀i : Fin 9,contact v b i.val=Fanout.patch v i.val := by decide +kernel

theorem four : ∀v b : Bool,ray (contact v b) 4 6=(!b) ∧
    ray (contact v b) 4 7=true ∧ ray (contact v b) 4 8=v := by decide +kernel

theorem cone {x y : Row} (h : ∀j : Int,-2≤j → j≤8 → x j=y j) (t : Nat)
    (j : Int) (l : -2+2*↑t≤j) (r : j≤8) : ray x t j=ray y t j := by
  induction t generalizing j with
  | zero => simpa [ray,Rule30.run] using h j (by omega) r
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,
      ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) r]

variable {x y : Row} {v b : Bool} {k : Nat}

theorem meet (e : Waiting x v y k b) (i : Int) (l : -2≤i) (r : i≤8) :
    ray x (4*k) i=contact v b i := by
  have g := known v b
  by_cases a : i= -2
  · subst i;exact (arrived e).1.trans g.1.symm
  by_cases c : i= -1
  · subst i;exact (arrived e).2.trans g.2.1.symm
  have f : contact v b (↑i.toNat)=Fanout.patch v (↑i.toNat) :=
    g.2.2 ⟨i.toNat,by omega⟩
  rw [show (↑i.toNat:Int)=i by omega] at f
  exact (rest e i (by omega) r).trans f.symm

theorem read (e : Waiting x v y k b) :
    ray x (arrival k) 6=(!b) ∧ ray x (arrival k) 7=true ∧ ray x (arrival k) 8=v := by
  rw [arrival,Carrier.add,cone (meet e) 4 6 (by decide) (by decide),
    cone (meet e) 4 7 (by decide) (by decide),cone (meet e) 4 8 (by decide) (by decide)]
  exact four v b

theorem write (e : Waiting x v y k b) :
    ray x (arrival k+1) 8=b ∧ ray x (arrival k+1) 9=false ∧
    ray x (arrival k+1) 10=(!v) := by
  obtain ⟨f,g,z⟩ := read e
  have h := waiting e (Nat.le_refl _)
  rw [Carrier.advance,Carrier.advance,Carrier.advance,
    show (8:Int)-2=6 by decide,show (8:Int)-1=7 by decide,show (9:Int)-2=7 by decide,
    show (9:Int)-1=8 by decide,show (10:Int)-2=8 by decide,show (10:Int)-1=9 by decide,
    f,g,z,h]
  simp [localRule]

theorem compare (e : Waiting x v y k b) : ray x (arrival k+2) 10=(v == b) := by
  obtain ⟨a,c,d⟩ := write e
  rw [show arrival k+2=arrival k+1+1 by omega,Carrier.advance,
    show (10:Int)-2=8 by decide,show (10:Int)-1=9 by decide,a,c,d]
  cases v <;> cases b <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
