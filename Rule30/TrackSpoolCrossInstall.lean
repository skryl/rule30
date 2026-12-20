import Rule30.TrackSpoolCrossTape

/-!
The distant separators leave all earlier depth-family passages intact.
Between separators a lane contains exactly one mutable site, the same
physical starting contact used by the period-five return gate.
-/
namespace Rule30.TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {r d : Nat} {z : Int} {b : Bool} {bs : Word}

theorem extend (n : Nat) : fill stock 3 ++ fill stock n=fill stock (n+3) := by
  simp only [fill,List.nil_append,List.append_assoc]

theorem shape (r : Nat) (b : Bool) :
    lane r b=sep ++ (fill stock (r+3) ++ (input b ++ fill stock (r+3))) := by
  rw [lane,pre,post,←extend r]
  simp only [List.append_assoc]

theorem plain (n i : Nat) (h : i<10*n) :
    (fill stock n)[i]?=some (decide (i%5<3)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [fill]
    by_cases v : i<10
    · rw [List.getElem?_append_left (by exact v)]
      have e : ∀ j : Fin 10,stock[j.val]?=some (decide (j.val%5<3)) := by decide +kernel
      exact e ⟨i,v⟩
    rw [List.getElem?_append_right (by exact Nat.le_of_not_lt v),
      show stock.length=10 from rfl,ih (i-10) (by omega)]
    exact congrArg some (decide_eq_decide.mpr (by omega))

theorem sourceBit (r i : Nat) (b : Bool) (l : 10≤i) (u : i<pitch r) :
    (lane r b)[i]?=some (if i=jump r+2 then b else decide (i%5<3)) := by
  have f : (fill stock (r+3)).length=10*(r+3) := size _ _
  unfold jump
  unfold pitch at u
  rw [shape,List.getElem?_append_right l,show sep.length=10 from rfl]
  by_cases a : i-10<10*(r+3)
  · rw [List.getElem?_append_left (by rwa [f]),plain _ _ a,if_neg (by omega)]
    exact congrArg some (decide_eq_decide.mpr (by omega))
  rw [List.getElem?_append_right (by rw [f];omega),f]
  let j := i-10-10*(r+3)
  change (input b++_)[j]?=_
  by_cases c : j<5
  · rw [List.getElem?_append_left (by exact c)]
    have t : ∀ k : Fin 5,(input b)[k.val]?=
        some (if k.val=2 then b else decide (k.val%5<3)) := by cases b <;> decide +kernel
    have e := t ⟨j,c⟩
    dsimp only at e
    rw [e]
    unfold j
    split <;> split <;> first | rfl | omega | exact congrArg some (decide_eq_decide.mpr (by omega))
  rw [List.getElem?_append_right (by exact Nat.le_of_not_lt c),
    show (input b).length=5 from rfl,plain _ _ (by unfold j at *;omega),if_neg (by unfold j at *;omega)]
  exact congrArg some (decide_eq_decide.mpr (by unfold j at *;omega))

theorem near (h : Fits x z r (b::bs)) (l : Depth.radius d≤r) :
    Depth.near x d (start z r) b := by
  have a := (split _ h).1
  intro i j k
  let n := (z-i).toNat
  have low : 10≤n := by unfold start jump at k;unfold n;omega
  have high : n<pitch r := by unfold start jump at j;unfold n pitch;omega
  have eq : z-↑n=i := by unfold start jump at k;unfold n;omega
  have f := look x 0 z (pitch r) n high
  rw [a,sourceBit _ _ _ low high,eq,raw,run,Int.natCast_zero,Int.add_zero] at f
  rw [←Option.some.inj f,Front.initial,Window.setAt,Pulse.base]
  unfold start jump
  split <;> split <;> first | rfl | omega | exact decide_eq_decide.mpr (by omega)

theorem restrict {w : Word} (h : Fits x z r (bs++w)) : Fits x z r bs := by
  rw [Fits,ribbon,List.flatMap_append,List.length_append,collect] at h
  exact (List.append_inj h (length _ _ _ _)).1

end Rule30.TrackSpool.Cross
