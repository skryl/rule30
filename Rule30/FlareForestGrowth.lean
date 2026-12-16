import Rule30.FlareForestRecover

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

open Intercept (pairs size join tickAt)

def doubling : Program :=
  ⟨2,by decide,fun i => if i.val=0 then [] else [false,true,false,true]⟩

theorem aligned : Aligned doubling := by
  change ∀ i : Fin 2,_=_
  decide +kernel

theorem stepPair (m : Nat) :
    rows doubling 0 (pairs (m+1)) 2=start doubling 0 (pairs (m+2)) := by
  rw [Intercept.pair,rows]
  have e : iterateSource next (start doubling 0 (false::true::pairs m)) 2 =
      start doubling 0 (pairs m++pairs 2) := by
    rw [iterateSource,pop,if_neg (by decide),List.append_nil,iterateSource,pop,if_pos rfl,iterateSource]
    rfl
  rw [e,join]

theorem grows (j : Nat) :
    rows doubling 0 [false,true] (2*j)=start doubling 0 (pairs (j+1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,rows,compose,←rows,ih]
    exact stepPair j

theorem live : persistent doubling [false,true]=true := by decide +kernel

theorem unbounded (j : Nat) :
    let w := [false,true]
    let y := (code doubling).row w
    Track (rows doubling 0 w (2*j)) (run y (tickAt (2*j))) (2*j) ∧
    (rows doubling 0 w (2*j)).tape.length=2*j+2 ∧
    ∀ t, ¬Mill.double (Mill.trace y 2) t := by
  dsimp only
  rw [encoded]
  refine ⟨⟨_,?_,rfl,rfl⟩,?_,(steadyColumn live).1.absent⟩
  · intro i _
    exact survives (e:=2) aligned (by decide) live i
  rw [grows]
  exact (size (j+1)).trans (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
