import Rule30.MiniChange

/-!
Two preloaded programs differing in one target produce entire rows
differing in just that site at the tick before the write.
-/
namespace Rule30.Diagonal.Packets.Mini
open Sections
open GrowingWord (two three put)

theorem shared (ys xs : Records) (b d z : Bool) :
    Same (20*ys.length+7) (cards (ys++(b,d)::xs)) (cards (ys++(b,z)::xs)) := by
  induction ys with
  | nil =>
    intro j hj
    rw [List.nil_append,List.nil_append,cards,cards,entry,entry,
      GrowingWord.inside _ _ _ (by rw [op_size];exact hj),
      GrowingWord.inside _ _ _ (by rw [op_size];exact hj)]
  | cons a ys ih =>
    rcases a with ⟨a,c⟩
    rw [List.cons_append,List.cons_append,cards,cards,List.length_cons,
      show 20*(ys.length+1)+7=20+(20*ys.length+7) by omega]
    exact extends_entry _ _ ih

theorem replacement (x : Bool) (ys xs : Records) (b d z : Bool) :
    let r := row (ys++(b,d)::xs) x
    let q := row (ys++(b,z)::xs) x
    run q (28*ys.length+9) =
      Forward.put (run r (28*ys.length+9)) (-2-12*ys.length-5) z := by
  let s := 8*ys.length+2
  let m := 2+20*ys.length+7
  let w := fun a => ys++(b,a)::xs
  have e (a : Bool) :
      readAt (run (initial (w a) x) (s+m)) (↑s-↑m) =
        put (true,a) (load (streamIn (cards xs))) := by
    have h := orbit (w a) x ys.length
    rw [show (w a).drop ys.length=(b,a)::xs by unfold w;simp] at h
    have p := h.operation.armed.2.2
    rw [← Sweep.orbit (blank _ _)] at p
    funext i
    exact (tailAt _ _ _ i).symm.trans (congrFun p i)
  have f : Same m (pairAt (initial (w z) x) 0) (pairAt (initial (w d) x) 0) := by
    rw [initial,initial,realize_all,realize_all,raw,raw,
        show m=2+(20*ys.length+7) by unfold m;omega]
    exact append_same [two,three] (Supply.prepare x (shared ys xs b z d))
  dsimp only
  rw [row,row,← run_add,← run_add,show 2+(28*ys.length+9)=s+m by unfold s m;omega,
    show -2-12*(ys.length:Int)-5=(↑s:Int)-m by unfold s m;omega]
  funext j
  by_cases le : j≤(s:Int)-m
  · exact Supply.same_left (e d) (e z) j le
  rw [Forward.put,if_neg (by omega)]
  exact Supply.same_right (blank _ _) (blank _ _) f _ _ (by omega) (by omega)

end Rule30.Diagonal.Packets.Mini
