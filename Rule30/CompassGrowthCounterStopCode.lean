import Rule30.CompassGrowthCounterStopShield

/-!
A finite patch between fixed period-143 and blank tails. The
encoder uses the ordinary binary pair and the launch number
2(Y+1). It has no branch selecting a halting or a silent patch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
open Queue.Flare (bit terminal)

def exterior : Period where
  bits := List.ofFn fun i : Fin 143 => bit (17-↑i.val)
  positive := by rw [List.length_ofFn];decide

theorem exterior_read (k : Nat) : exterior.read k=bit (17-↑k) := by
  simp only [exterior,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  exact Queue.Flare.same (by omega)

theorem blank (x y : Nat) (i : Int) (h : offset (x+y)<i) : seed x y i=false := by
  let q := layout (x+y)
  have d : q.aux 0<0 := by
    have b := (q.d.tape.deeper 1).room
    change (0:Int)-↑(q.d.tape.e.distance (q.d.tape.i+1))<0
    change 5≤q.d.tape.e.distance (q.d.tape.i+1) at b
    omega
  have e : terminal (x+y)=left (x+y)+7 := rfl
  have u : terminal (x+y)<i := by
    unfold offset at h
    change (layout (x+y)).aux 0<0 at d
    omega
  have a := Pulse.dark (x:=Rule30.Counter.one) (j:=0)
    (fun k hk => by simp [Rule30.Counter.one,show k≠0 by omega])
    (time q y (beginAt q x))
  rw [seed,if_neg (by omega),if_neg (by omega)]
  exact a.2 _ (by omega)

def patch (x y : Nat) := List.ofFn fun i : Fin (offset (x+y)+1-left (x+y)).toNat =>
  seed x y (left (x+y)+↑i.val)

def code : Encoding where
  left := exterior
  right := Watched.code.right
  start u := left ((Growth.operands u).1+(Growth.operands u).2)
  data u := patch (Growth.operands u).1 (Growth.operands u).2

theorem encoded (x y : Nat) : code.row (Growth.input x y)=seed x y := by
  have a : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  funext i
  rw [Encoding.row]
  simp only [code,a]
  split
  · rename_i h
    rw [exterior_read,seed,if_pos h]
    congr 1
    omega
  dsimp only
  split
  · simp only [patch,a,List.get_eq_getElem,List.getElem_ofFn]
    rw [show left (x+y)+↑(i-left (x+y)).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [blank _ _ _ (by omega)]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
