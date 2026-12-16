import Rule30.FlareDockPort

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

def code : Encoding where
  left := Intercept.left
  right := ⟨[false],by decide⟩
  start w := point (slot (w.length/2))
  data w :=
    let m := w.length/2
    List.ofFn fun i : Fin 110 =>
      launch m (!(w.getLast?.getD true)) (point (slot m)+↑i.val)

variable {m n t : Nat} {v w : Bool}

theorem patch (a : Word) : (code.data a).length=110 := by dsimp only [code]; rw [List.length_ofFn]

theorem encoded (h : 0<m) (v : Bool) : code.row (input m v)=launch m v := by
  have z : (!(input m v).getLast?.getD true)=v := (List.cons.inj (data v h)).1
  have r : (input m v).length/2=m := by
    rw [input,List.length_append,size]
    cases v <;> simp [extra] <;> omega
  funext j
  rw [Encoding.row]
  dsimp only [code]
  simp only [r,z,List.length_ofFn]
  split
  · rename_i b
    rw [sameUntil _ _ _ (by rw [distance];omega),seed,board,if_neg (by omega)]
    simp only [left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
      Mill.Socket.bare]
    exact same (by unfold point base at *;omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [r,z,show point (slot m)+↑(j-point (slot m)).toNat=j by omega]
  simp [launch,shore,distance,show j≠point (slot m) by omega,
    show ¬j<point (slot m)+102 by omega,show ¬j<point (slot m)+102+8 by omega,Period.read]

theorem single (m : Nat) (i : Int) :
    launch m false i≠launch m true i ↔ i=point (slot m) := by
  by_cases e : i=point (slot m) <;> simp [launch,e]

/-- At any common ordinary tick up through exhaustion, including
non-command dates, equal rows force equal lengths and final letters. -/
theorem injective (a : v=true → t≤tickAt (slot m)) (b : w=true → t≤tickAt (slot n))
    (e : run (launch m v) t=run (launch n w) t) : m=n ∧ v=w := by
  let j := (t+571)/572
  have h : t≤tickAt j := by unfold j tickAt;omega
  have f := congrArg (fun x => run x (tickAt j-t)) e
  dsimp only at f
  rw [←run_add,←run_add,Nat.add_sub_of_le h] at f
  exact unique (j:=j) (fun u => by have := a u;unfold j;unfold tickAt at *;omega)
    (fun u => by have := b u;unfold j;unfold tickAt at *;omega) f

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
