import Rule30.DoubleTapeCascadeArrival

/-! A delayed unbounded borrow with two fixed periodic tails. A
single edit advances the geometric endpoint without changing the
timed operand or preparing any subsequent borrow. All terminal
readouts lie on the same absolute left-moving ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def leftInput : Row := fun i => key.testBit ((i-216+4304)%4064).toNat
def leftPeriod := frame leftInput 7
def slot (n m : Nat) := marker (2*m)-8080*n
def panel (b n m : Nat) := shift (timed (digits b (width b)) n m) (8080*n)
def docked (x : Row) (n : Nat) := shift x (-8080*n)
def landed (x : Row) (n : Nat) := frame (docked x n) (4040*n+1)
def clock (n k : Nat) := 4040*n+1+8*k
def ray (x : Row) (t : Nat) := Rule30.run x t (202-t)

theorem leftPeriod.fixed (i : Int) : leftPeriod (i+4064)=leftPeriod i := by
  have same : shift leftInput 4064=leftInput := by
    funext j
    rw [shift,leftInput,leftInput,show (j+4064-216+4304)%4064=(j-216+4304)%4064 by omega]
  exact congrFun ((move leftInput 4064 7).symm.trans (congrArg (fun x => frame x 7) same)) i

theorem rightPeriod.fixed (i : Int) : stock 1928 (i+101)=stock 1928 i := by
  rw [stock,stock]
  exact bit.same (by omega)

theorem panel.patch (b n m : Nat) :
    (∀ i<(-4304:Int)-4064*↑(width b+505*n+1:Nat), panel b n m i=leftPeriod i) ∧
    (∀ i>slot n m, panel b n m i=stock 1928 i) := by
  constructor
  · intro i lo
    rw [panel,shift,timed,clear,if_neg (by unfold marker;omega),
      quiet.lower _ _ _ (by unfold seam syncBase anchor;rw [digits.length];omega)]
    have moved : shift (profile (anchor (505*n+1))) (8080*n)=profile 216 := by
      funext j
      rw [shift,profile,profile,show j+8080*n-anchor (505*n+1)=j-216 by unfold anchor;omega]
    have eq : frame (profile (anchor (505*n+1))) 7 (i+8080*n)=frame (profile 216) 7 i := by
      rw [←moved,move,shift]
    rw [eq,leftPeriod]
    apply light_cone
    intro k _ hi
    rw [profile,ether.periodic _ (by omega),leftInput]
  intro i hi
  unfold slot at hi
  rw [panel,shift,timed,clear,if_neg (by omega),quiet.upper _ _ _ (by unfold marker at hi;omega),
    base,if_neg (by unfold marker at hi;omega),stock,stock]
  exact bit.same (by omega)

theorem panel.docked (b n m : Nat) :
    Cascade.docked (panel b n m) n=timed (digits b (width b)) n m := by
  funext i
  rw [Cascade.docked,panel,shift,shift,show i+ -8080*n+8080*n=i by omega]

theorem landed.trigger (x : Row) (n : Nat) :
    landed x n 200=ray x (clock n 0) := by
  rw [landed,docked,move,shift,frame,ray,clock,Nat.mul_zero,Nat.add_zero,
    show (200:Int)+ -8080*n+↑(4040*n+1:Nat)=202-↑(4040*n+1:Nat) by omega]

theorem landed.terminal (x : Row) (n k : Nat) :
    last (landed x n) 200 k=ray x (clock n k) := by
  rw [last,landed,docked,←add,move,shift,frame,ray,clock,
    show (200:Int)-16*k+ -8080*n+↑(4040*n+1+8*k:Nat)=202-↑(4040*n+1+8*k:Nat) by omega]

theorem Armed.absolute {x : Row} {b n m : Nat}
    (s : Armed (docked x n) (digits b (width b)) n m) (le : n≤m)
    (k : Nat) (lo : width b≤k) :
    opening (landed x n) 200 k=b ∧ ray x (clock n 0)=decide (n=m) ∧
    ray x (clock n k)=decide (n=m ∧ b=0) ∧
    closing (landed x n) 200 k+(ray x (clock n 0)).toNat=b+4^k*(ray x (clock n k)).toNat := by
  rw [←landed.trigger,←landed.terminal]
  exact s.run le k lo

theorem panel.run (b n m : Nat) (le : n≤m) (k : Nat) (lo : width b≤k) :
    let x := panel b n m
    opening (landed x n) 200 k=b ∧ ray x (clock n 0)=decide (n=m) ∧
    ray x (clock n k)=decide (n=m ∧ b=0) ∧
    closing (landed x n) 200 k+(ray x (clock n 0)).toNat=b+4^k*(ray x (clock n k)).toNat :=
  Armed.absolute (b:=b) (m:=m) (by rw [panel.docked];exact timed.ready _ _ _) le k lo

theorem panel.compare (b n m : Nat) (lt : n<m) :
    let x := panel b n m
    let i := slot n n
    let y := clear x i
    x i=true ∧ y i=false ∧ (∀ j≠i, y j=x j) ∧
    (∀ t≤4040*n, ∀ j<200, frame (Cascade.docked x n) t j=frame (Cascade.docked y n) t j) ∧
    ray x (clock n 0)=false ∧ ray y (clock n 0)=true ∧
    ∀ k≥width b, opening (landed x n) 200 k=b ∧ opening (landed y n) 200 k=b ∧
      closing (landed x n) 200 k=b ∧ ray x (clock n k)=false ∧
      ray y (clock n k)=decide (b=0) ∧
      closing (landed y n) 200 k+1=b+4^k*(ray y (clock n k)).toNat := by
  let ds := digits b (width b)
  let x := panel b n m
  let y := clear x (slot n n)
  have a : Armed (Cascade.docked x n) ds n m := by
    unfold x
    rw [panel.docked]
    exact timed.ready _ _ _
  obtain ⟨set,short⟩ := timed.shorten ds n m lt
  have now : Armed (Cascade.docked y n) ds n n := by
    have eq : Cascade.docked y n=clear (Cascade.docked x n) (marker (2*n)) := by
      funext j
      simp only [Cascade.docked,shift,y,clear,
        show j+ -8080*n=slot n n ↔ j=marker (2*n) by unfold slot;omega]
    rw [eq]
    unfold x
    rw [panel.docked]
    exact short
  have off : ray x (clock n 0)=false := by
    rw [←landed.trigger]
    exact (a.launch (Nat.le_of_lt lt)).1.trans (decide_eq_false (by omega))
  have on : ray y (clock n 0)=true := by
    rw [←landed.trigger]
    exact (now.launch (Nat.le_refl n)).1.trans (decide_eq_true rfl)
  refine ⟨?_,if_pos rfl,fun _ ne => if_neg ne,?_,off,on,?_⟩
  · rw [panel,shift,slot,Int.sub_add_cancel]
    exact set
  · intro t ht j hj
    exact (a.before t (by omega) j hj).trans (now.before t ht j hj).symm
  intro k hi
  obtain ⟨p,_,r,s⟩ := a.absolute (Nat.le_of_lt lt) k hi
  obtain ⟨u,_,v,w⟩ := now.absolute (Nat.le_refl n) k hi
  rw [decide_eq_false (by omega : ¬(n=m ∧ b=0))] at r
  rw [off,r] at s
  rw [on] at w
  exact ⟨p,u,by simpa using s,r,by simpa using v,w⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
