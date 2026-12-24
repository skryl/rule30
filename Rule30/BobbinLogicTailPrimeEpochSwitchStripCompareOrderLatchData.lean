import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchPulse

/-! A short preparation word sets the second bit independently
of the result carried through the preceding program. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
open Carrier (Agree ray)

def data (q s : Bool) : List Bool :=
  (List.range 15).map (fun i => (if q then 0x1d23 else 0x4af6 : Nat).testBit i) ++ [s,true]

def setup (s : Bool) : List Commands.Op :=
  (List.range 21).map (fun i => ((if s then 0x3192 else 0x22116 : Nat).testBit i,false))

def lead (s : Bool) : Row := lay (setup s) terminal

def ready (x : Row) (q s : Bool) := valid x [] q ∧ covers x 1 (data q s)

theorem size (s : Bool) : (setup s).length=21 := by simp [setup]

theorem first (s : Bool) : head (lead s)=(false,false) := by
  cases s <;> rfl

private theorem prepared (q s : Bool) :
    ((setup s).foldl update [q,true]).take 2=[q,true] := by
  decide +revert +kernel

private theorem settled (q s : Bool) :
    (follow ((setup s).foldl update [q,true]) 8).take 17=data q s := by
  decide +revert +kernel

theorem cross (q s : Bool) :
    (pass (data q s)).take 17=data (!q) (s ^^ q) := by
  decide +revert +kernel

private theorem construct {x : Row} {q s : Bool} {us : List Commands.Op} {n m : Nat}
    (h : Agree 0 x (lay us terminal)) (v : loaded q (scan x))
    (z : us.length=n) (r : (us.foldl update [q,true]).take 2=[q,true])
    (e : (follow (us.foldl update [q,true]) m).take 17=data q s)
    (g : flip q m=q) :
    ready (Wake.view (ray x n) m) q s := by
  have a : covers x 1 [q,true] := ⟨v.1,v.2,True.intro⟩
  have u := (read h).1
  have b := execute h a
  rw [z] at u b
  have c := sub b 2
  rw [r] at c
  have k : valid (ray x n) [] q := ⟨u,c.1,c.2.1⟩
  have y := sub (again k b m) 17
  rw [e] at y
  have t := endless k m
  rw [g] at t
  exact ⟨t,y⟩

theorem load {x : Row} {q s : Bool} (h : Agree 0 x (lead s)) (v : loaded q (scan x)) :
    ready (Wake.view (ray x 21) 8) q s :=
  construct (us:=setup s) h v (size s) (prepared q s) (settled q s) (by cases q <;> rfl)

theorem move {x : Row} {q s : Bool} (h : ready x q s) :
    ready (Wake.view x 1) (!q) (s ^^ q) := by
  have f := sub (pulse h.1 h.2) 17
  rw [cross] at f
  exact ⟨repeatBit h.1,f⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
