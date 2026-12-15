import Rule30.CompassGrowthCounterRacePairTagGuardResult

/-!
The first bit x and the second bit y of an actual two-item input
may vary independently. After a single tick sites 9 and 10 contain
their complements. Site 9 one tick later computes NAND.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Queue.Flare (Base bit)
open Cancel (meet)
open Center.Reverse (word)

def tick (n : Nat) := start n 0
def panel (n : Nat) (y : Bool) := run (seed n (some y)) (tick n)

def readA (z : Row) := z 8
def readB (z : Row) := if z 6 then !z 10 else z 8
def readC (z : Row) := !z 8

structure Gate (z : Row) (y : Bool) : Prop where
  loaded : Loaded z y
  pure : Base z 6 (Cancel.color 9)
  live : y=true → Cycle z
  cold : y=false → ∃n,z=PairTag.cold n

variable {n : Nat} {z : Row} {x y : Bool}

theorem tick_eq (n : Nat) : tick n=meet n+6 := by rw [tick,start_eq]

theorem gate_of (c : Cycle z) : Gate z true :=
  ⟨c.hold,(c 0).1,fun _ => c,by simp⟩

theorem initial (n : Nat) (y : Bool) : Gate (panel n y) y := by
  cases y
  · refine ⟨PairTag.first n false,?_,by simp,fun _ => ⟨n,rfl⟩⟩
    intro i l
    rw [panel,tick_eq,seed,if_neg (by decide),standby_row _ _ (by omega),
      standby,if_pos l]
    apply Queue.Flare.same
    unfold Cancel.color
    omega
  exact gate_of (running n 0)

theorem Gate.same (g : Gate z y) : pointIn z true=z := by
  funext i
  rw [pointIn,Growth.replace]
  split
  · rename_i e
    exact e.symm ▸ g.loaded.head.symm
  rfl

theorem Gate.visible (g : Gate z y) (x : Bool) :
    readA (pointIn z x)=x ∧ second (pointIn z x)=y ∧ pointIn z x 9=true := by
  have a : (z 10 || z 11)=y := g.loaded.other
  simp [readA,second,pointIn,Growth.replace,g.loaded.nine,a]

theorem Gate.copy (g : Gate z y) (x : Bool) :
    step (pointIn z x)=put (step z) x := by
  funext i
  have a := g.loaded
  by_cases u : i=9
  · subst i
    change localRule (pointIn z x 8) (pointIn z x 9) (pointIn z x 10)=put (step z) x 9
    simp [pointIn,Growth.replace,a.nine,put,localRule]
  rw [put,Growth.replace,if_neg u,step,step]
  by_cases h : i=7
  · subst i
    simp [pointIn,Growth.replace,a.seven,localRule]
  by_cases k : i=8
  · subst i
    change localRule (pointIn z x 7) (pointIn z x 8) (pointIn z x 9)=localRule (z 7) (z 8) (z 9)
    simp [pointIn,Growth.replace,a.nine,localRule]
  simp only [pointIn,Growth.replace,if_neg (show i-1≠8 by omega),if_neg k,
    if_neg (show i+1≠8 by omega)]

theorem Gate.lower (g : Gate z y) : Base (step z) 8 124 := by
  have a : Base z 8 85 := by
    intro i h
    by_cases e : i<6
    · rw [g.pure _ e]
      apply Queue.Flare.same
      unfold Cancel.color
      omega
    rcases show i=6 ∨ i=7 by omega with rfl|rfl
    · exact g.loaded.six.trans (by decide)
    exact g.loaded.seven.trans (by decide)
  exact a.next (d:=false) (.inr (.inl (by decide)))

theorem Gate.pins (g : Gate z y) (x : Bool) :
    let a := step (pointIn z x)
    a 6=true ∧ a 8=false ∧ a 9=(!x) ∧ a 10=(!y) := by
  have b := g.loaded.next
  rw [g.copy]
  dsimp only
  simp [put,Growth.replace,b.eight,b.ten,g.lower 6 (by decide)]
  decide

theorem Gate.nand (g : Gate z y) (x : Bool) :
    let a := step (pointIn z x)
    let b := step a
    readB a=y ∧ readC b=(!x) ∧ b 8=x ∧ b 9=(!(x && y)) := by
  obtain ⟨u,v,w,d⟩ := g.pins x
  have f : step (step (pointIn z x)) 8=x := (g.loaded.follow x).2
  dsimp only
  rw [readB,u,if_pos rfl,d,Bool.not_not,readC,f]
  refine ⟨rfl,rfl,rfl,?_⟩
  change localRule (step (pointIn z x) 8) (step (pointIn z x) 9) (step (pointIn z x) 10)=_
  rw [v,w,d]
  cases x <;> cases y <;> decide

theorem Gate.arrival (g : Gate z y) : Incoming (step (pointIn z false)) := by
  rw [g.copy]
  change Queue.Flare.Band (put (step z) false) 8 124 5 (Queue.Flare.flight 2)
  constructor
  · intro i l
    rw [put,Growth.replace,if_neg (by omega),g.lower _ l]
  have h : ∀i : Fin 32,i.val.testBit 0=false → i.val.testBit 1=true →
      (Queue.Flare.flight 2).testBit i.val=true := by decide +kernel
  apply h ⟨word _ _ 5,Center.Reverse.short ..⟩
  · rw [Center.word_bit _ _ (by decide)]
    change put (step z) false 8=false
    rw [put,Growth.replace,if_neg (by decide)]
    exact g.loaded.next.eight
  rw [Center.word_bit _ _ (by decide)]
  change put (step z) false 9=true
  rw [put,Growth.replace,if_pos rfl];rfl

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
