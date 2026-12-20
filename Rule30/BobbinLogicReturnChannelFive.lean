import Rule30.BobbinLogicReturnChannelRelative

/-! Once a five-state code supports a single nonconstant action,
the same labeling makes every allowed action a rotation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
open Action (act rep)
set_option Elab.async false

variable {xs : List Tape} {u v s : Tape}

def label (u s : Tape) (i : Digit) := act (rep u i.val) s

theorem includes (a : holds xs u) (b : s∈xs) (i : Digit) : label u s i∈xs :=
  stable.many a i.val _ b

theorem spans (a : holds xs u) (b : s∈xs) (h : act u s≠s)
    (n : xs.length≤5) (t : Tape) (c : t∈xs) : ∃i,label u s i=t := by
  apply Classical.byContradiction
  intro e
  let digits : Tape := [0,1,2,3,4]
  let ys := digits.map (label u s)
  have z : t∉ys := by
    intro l
    obtain ⟨i,_,d⟩ := List.mem_map.mp l
    exact e ⟨i,d⟩
  have q : ys.Nodup :=
    List.Pairwise.map _ (fun i j k r => k (orbit h i j r)) (by decide : digits.Nodup)
  have f : t::ys⊆xs := by
    intro i l
    rcases List.mem_cons.mp l with rfl|l
    · exact c
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp l
    exact includes a b j
  have g : 6≤xs.length := count (List.nodup_cons.mpr ⟨z,q⟩) f
  omega

theorem period (a : holds xs u) (b : s∈xs) (h : act u s≠s)
    (n : xs.length≤5) : act (rep u 5) s=s := by
  obtain ⟨⟨i,l⟩,e⟩ := spans a b h n _ (stable.many a 5 _ b)
  cases i with
  | zero =>
    change act (rep u 0) s=_ at e
    rw [rep,Action.none] at e
    exact e.symm
  | succ i =>
    change act (rep u (i+1)) s=act (rep u (4+1)) s at e
    rw [Action.rep.back,Action.rep.back u 4,Action.append,Action.append _ u] at e
    have k := orbit h ⟨i,by omega⟩ 4 (Stack.Countdown.cancel e)
    have m := congrArg Fin.val k
    change i=4 at m
    omega

theorem sum (a : holds xs u) (b : s∈xs) (h : act u s≠s)
    (n : xs.length≤5) (i j : Digit) :
    act (rep u i.val) (label u s j)=label u s (i+j) := by
  rw [label,label,←Action.append,←Action.rep.add]
  change act (rep u (j.val+i.val)) s=act (rep u ((i.val+j.val)%5)) s
  by_cases e : i.val+j.val<5
  · rw [Nat.add_comm j.val,Nat.mod_eq_of_lt e]
  rw [show j.val+i.val=5+(i.val+j.val)%5 by omega,Action.rep.add,
    Action.append,period a b h n]

theorem rotation (a : holds xs u) (b : s∈xs) (h : act u s≠s)
    (n : xs.length≤5) (g : holds xs v) :
    ∃j,∀i,act v (label u s i)=label u s (i+j) := by
  obtain ⟨j,d⟩ := spans a b h n _ (g _ b)
  refine ⟨j,fun i => ?_⟩
  have r := commute (stable.many a i.val) g b (by omega)
  rw [Action.append,Action.append,←d] at r
  exact r.trans (sum a b h n i j)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
