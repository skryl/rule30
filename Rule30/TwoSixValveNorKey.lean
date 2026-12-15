import Rule30.TwoSixValveNorMachine

/-!
One stationary stream, two unary lengths, then the raw vector.
The first bit is zero so the first discovered ray can serve as
a false reference. The halt bit in the stream is also blank.
-/
namespace Rule30.Two.Six.Valve.Nor.Register
open Ray (Table)
open Ray.Field (Board Calibrated)
open Log (Entry)
variable {m d i : Nat} {s : Board} {u : Track.Port}

def key (p : Table m) (e : Entry m) : List Bool :=
  let d := e.2.length
  List.ofFn fun j : Fin (total m d) =>
    if j.val<skip m d then decide (j.val=m+1 ∨ j.val=m+2+d)
    else raw p e (j.val-skip m d)

theorem length (p : Table m) (e : Entry m) : (key p e).length=total m e.2.length :=
  List.length_ofFn

theorem head (p : Table m) (e : Entry m) (l : i<skip m e.2.length) :
    Rail.tape (key p e) i=decide (i=m+1 ∨ i=m+2+e.2.length) := by
  have x : i<(key p e).length := by rw [length,total];omega
  rw [Rail.tape,List.getElem?_eq_getElem x,Option.getD_some]
  simp only [key,List.getElem_ofFn,if_pos l]

theorem tail (p : Table m) (e : Entry m) (l : i<size m e.2.length) :
    Rail.tape (key p e) (skip m e.2.length+i)=raw p e i := by
  have x : skip m e.2.length+i<(key p e).length := by rw [length,total];omega
  rw [Rail.tape,List.getElem?_eq_getElem x,Option.getD_some]
  simp only [key,List.getElem_ofFn,if_neg (by omega : ¬skip m e.2.length+i<skip m e.2.length),
    Nat.add_sub_cancel_left]

theorem loaded (h : Calibrated s) (p : Table m) (e : Entry m)
    (l : Track.Load s (key p e) (total m e.2.length) u) :
    Stores s (blank m e.2.length) u.now (raw p e) := by
  have f := (l.ready h).2.2
  have r : cell s u.now 0=false := by
    rw [cell,f _ (by unfold total skip;omega),head p e (by unfold skip;omega)]
    exact decide_eq_false (by omega)
  intro j
  rw [bit,r,Bool.xor_false]
  by_cases q : j<size m e.2.length
  · simp only [blank,Layout.get,if_pos q]
    rw [cell,f _ (by unfold total;omega),tail p e q]
  simp only [blank,Layout.get,if_neg q,r,raw,past p e (Nat.le_of_not_lt q)]
  simp

end Rule30.Two.Six.Valve.Nor.Register
