import Rule30.ForwardLoomBobbinIndexRail

/-! Regular command numbers for both halves of each table entry, independent of all data. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Index
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000

def place (n h m i s : Nat) := epoch n h m s+5*i+Twin.offsetAt s

theorem hit (a v : Word) (m : Nat) (b : Bool) (s : Nat) (l : s<3) :
    let u := a++card m b++v
    codes (raised u)
      (place u.length (u.count true) (m+2) (a.length+(m+2)*a.count true+(m+2)) s) s b := by
  let u := a++card m b++v
  let d := m+2
  let t := epoch u.length (u.count true) d s
  let pre := band a d (digit s)++copies Y d
  let k := t+pre.length
  obtain ⟨r,e⟩ := railPair m s b
  have w : line source (raised u) t=
      pre++(output s b++(output s (!b)++(r++band v d (digit s)))) := by
    rw [show t=epoch u.length (u.count true) d s from rfl,reach _ _ _ l]
    change band (a++card m b++v) d (digit s)=_
    rw [join,join,show band (card m b) d (digit s)=_ from e]
    simp only [d,pre,List.append_assoc]
  have len : (birth (digit s)).length=5 := by
    unfold digit;split
    · rfl
    split <;> rfl
  have p : pre.length=5*(a.length+d*a.count true+d) := by
    rw [List.length_append,width_eq _ _ _ len,copies.length,show Y.length=5 from rfl,
      width,Nat.mul_add 5 (_+_)]
  have y : k%5=4 := by
    have q := residue u.length (u.count true) d
    rw [date,width] at q
    dsimp only [k,t,epoch]
    rw [p,width,Nat.mul_left_comm s]
    omega
  have z := sweep w
  rw [List.append_assoc,List.append_assoc] at z
  change codes (raised u) (t+5*(a.length+d*a.count true+d)+Twin.offsetAt s) s b
  rw [←p]
  exact rails _ _ _ _ _ l y z

end Rule30.ForwardLoom.Bobbin.Fifo.Index
