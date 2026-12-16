import Rule30.CopperTwiceContact

/-! The quiet row at the same opportunity parses with a leading
zero. It precedes that row's genuine fourth command. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Binary (age body Mark parse capacity)

variable (q : Setup)

theorem later (m : Nat) : epoch m < stamp m false 3 := by
  change epoch m<age 3 (current m false 3).tape-age 0 (input false)
  rw [twoWrites,show (second m (tail false++generated m)).tape=false::generated m from rfl]
  have e := negativeAge m
  have a : body (alt m)=body (generated m)+1 := by
    rw [alt,generated,block]
    simp [body,Bool.toNat];omega
  have z : 0<body (generated m) := by simp [generated,block,body];omega
  rw [show age 0 (input false)=45 from rfl,age,a] at e
  rw [show age 0 (input false)=45 from rfl,age,body,show Bool.toNat false=0 from rfl]
  omega

theorem rawMiss :
    let c := sender q false
    parse c (length q.m) (c.row (epoch q.m)) 3 (alt q.m)=true ∧
    ¬Mark c [length q.m,0] 1 (c.row (epoch q.m)) ∧
    epoch q.m < stamp q.m false 3 := by
  let c := sender q false
  have e : c.E+epoch q.m=age 3 (alt q.m) := negativeAge q.m
  have size : (alt q.m).length ≤ capacity c (length q.m) 3 := by
    have lower : 5≤c.E.log2 := by change 5≤Nat.log2 45;rw [Nat.le_log2 (by decide)];decide
    rw [capacity]
    simp [alt,zeros,count,length];omega
  have g := Queue.Binary.parsed c e size
  refine ⟨(g ..).mpr ⟨rfl,rfl⟩,?_,later _⟩
  rintro ⟨k,w,_,h⟩
  change parse c (length q.m) _ k (true::w)=true at h
  have r := ((g k _).mp h).2
  exact Bool.false_ne_true (List.cons.inj r).1.symm

end Rule30.Copper.Twice
