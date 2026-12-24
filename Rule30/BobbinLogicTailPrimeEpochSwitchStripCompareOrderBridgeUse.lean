import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeEvent

/-! A comparison with two independently chosen counts, a remote
transfer, a second conditional write, and a new latch. Swapping
the first counts preserves the entire receiving program. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
open Carrier (Agree ray)

def reader (c d n : Nat) (r s : Bool) : Station := ⟨n,[Order.write c d r],s⟩

def exampleRow (a b c d n : Nat) (r s u : Bool) :=
  row [Order.compare a b] false u [reader c d n r s]

theorem comparison (a b c d n : Nat) (r s u : Bool) :
    let p := start [Order.compare a b]
    let x := exampleRow a b c d n r s u
    let g := route p n
    let v := outlet p (reader c d n r s)
    let q := decide (a≤b)
    let z := r ^^ (q && decide (d<c))
    Latch.acts x p.time (gap p n+↑p.pos) q u ∧
      Rule30.run x g.time (↑g.time+1)=q ∧ Rule30.run x g.time (↑g.time+2)=true ∧
      Latch.acts x v.time v.pos z s ∧
      v.sends x z := by
  let cs := [Order.compare a b]
  let p := start cs
  let g := route p n
  let w := reader c d n r s
  have f : eval false cs=decide (a≤b) := compareNext _ _
  have h := initialPort cs false u
  rw [f] at h
  have k := Channel.reception (delivered h.1 n) w.program w.bit
  have e := k.2
  rw [loaded,scan,site,site] at e
  have z := written h.1 w
  have l : eval (decide (a≤b)) w.program=(r ^^ (decide (a≤b) && decide (d<c))) :=
    writeNext _ _ _ _
  rw [l] at z
  have g1 := physical h [w]
  have g2 := physical z []
  rw [offset,offset,Int.zero_add] at g1
  rw [offset,Int.zero_add] at g2
  exact ⟨g1,e.1,e.2,g2,z.1⟩

theorem samePort (a b : Nat) : start [Order.compare a b]=start [Order.compare b a] := by
  have g : (Order.compare a b).ticks=(Order.compare b a).ticks := by
    simp [Order.compare,Cell.ticks,Nat.add_comm a b]
  have k : padding [Order.compare a b]=padding [Order.compare b a] := by
    simp only [padding,ticks,List.length_singleton,g]
  have ext (p v : Port) (l : p.time=v.time) (j : p.pos=v.pos) : p=v := by
    rcases p with ⟨t1,i1,a1⟩
    rcases v with ⟨t2,i2,a2⟩
    change t1=t2 at l
    change i1=i2 at j
    subst t1 i1
    rfl
  apply ext
  · change Latch.launch [Order.compare a b]=Latch.launch [Order.compare b a]
    simp only [Latch.launch,complete,ticks_append,k,ticks,g]
  · simp only [start,complete,List.length_append,List.length_singleton,k]

theorem sharedReceiver (a b c d n : Nat) (r s u : Bool) :
    Agree 0 (exampleRow a b c d n r s u) (exampleRow b a c d n r s u) := by
  unfold exampleRow row
  rw [samePort a b,assemble,assemble,assemble,assemble]
  exact Channel.shared _ _ _ _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
