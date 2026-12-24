import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderWall

/-! A comparison followed by a write to a separately encoded target.
Swapping two unequal first operands changes the arriving register,
but leaves the entire remaining command row and both deadlines fixed. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order

def compare (a b : Nat) : Cell := ⟨a,b,false,false⟩

def write (c d : Nat) (target : Bool) : Cell := ⟨c,d,true,!target⟩

theorem compareNext (a b : Nat) : (compare a b).next false=decide (a≤b) := by
  by_cases h : a≤b <;> simp [Cell.next,compare,h]

theorem writeNext (c d : Nat) (q r : Bool) :
    (write c d r).next q=(r ^^ (q && decide (d<c))) := by
  by_cases h : c≤d
  · have f : ¬d<c := by omega
    simp [Cell.next,write,h,f]
  have f : d<c := by omega
  cases q <;> cases r <;> simp [Cell.next,write,h,f]

theorem transmit (a b c d : Nat) (r : Bool) (cs : List Cell) :
    let ps := [compare a b,write c d r]
    let x := initial (ps++cs) false
    let y := Rule30.run x (ticks ps)
    let i : Int := 5-↑(ticks ps)
    y i=(r ^^ (decide (a≤b) && decide (d<c))) ∧ y (i+1)=true ∧
    ∀j : Int,j≤0 → y (i-1+j)=tape (cs++List.replicate (padding (ps++cs)) identity) j := by
  let ps := [compare a b,write c d r]
  let ds := List.replicate (padding (ps++cs)) identity
  have f : valid (initial (ps++cs) false) (ps++(cs++ds)) false := by
    rw [←List.append_assoc]
    exact start _ _
  have result := current f
  have g : eval false ps=(r ^^ (decide (a≤b) && decide (d<c))) := by
    rw [eval]
    change (write c d r).next ((compare a b).next false)=_
    rw [compareNext,writeNext]
  rw [g] at result
  exact result

theorem swapped (a b : Nat) (h : a<b) (cs : List Cell) :
    let u := compare a b
    let v := compare b a
    let x := checkpoint (initial (u::cs) false) [u]
    let y := checkpoint (initial (v::cs) false) [v]
    u.ticks=v.ticks ∧ Carrier.Agree 0 x y ∧ x 1=true ∧ y 1=false ∧ x 2=true ∧ y 2=true := by
  let u := compare a b
  let v := compare b a
  have e : u.ticks=v.ticks := by unfold u v compare Cell.ticks;simp [Nat.add_comm a b]
  have l : padding (u::cs)=padding (v::cs) := by
    rw [padding,padding,ticks,ticks,List.length_cons,List.length_cons,e]
  have g := before [u] cs false
  have k := before [v] cs false
  rw [List.singleton_append,l] at g
  rw [List.singleton_append] at k
  have fg : eval false [u]=true := (compareNext a b).trans (decide_eq_true (by omega))
  have fk : eval false [v]=false := (compareNext b a).trans (decide_eq_false (by omega))
  rw [fg] at g
  rw [fk] at k
  exact ⟨e,fun i t => (g.1 i t).trans (k.1 i t).symm,g.2.1,k.2.1,g.2.2,k.2.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order
