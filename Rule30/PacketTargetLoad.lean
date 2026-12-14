import Rule30.PacketTargetSupport

/-!
Changing a target in the original finite program is exactly a single
physical site change just before its write. At that time every other
site on the entire line agrees, including the processed region.
-/
namespace Rule30.Diagonal.Packets
open Sections
open GrowingWord (append three two)

variable {u v : Tape} {n : Nat}

theorem append_same (p : List Digit) (h : Same n u v) :
    Same (p.length+n) (append p u) (append p v) := by
  intro i hi
  by_cases lt : i<p.length
  · rw [GrowingWord.inside _ _ _ lt,GrowingWord.inside _ _ _ lt]
  rw [show i=p.length+(i-p.length) by omega,GrowingWord.beyond,GrowingWord.beyond,
      h _ (by omega)]

theorem preload_same (b : Bool) (h : Same n u v) :
    Same (13+n) (preload b u) (preload b v) := by
  have e := append_same (relay (!b,b)) (h.backward (route true))
  rw [relay_size] at e
  exact e.backward _

theorem queue_same (ys xs zs : Records) (b d z : Bool) (w : Stream) :
    Same (241*ys.length+228) (queue w (ys++(b,d)::xs)) (queue w (ys++(b,z)::zs)) := by
  induction ys with
  | nil =>
    intro i hi
    change i<228 at hi
    rw [List.nil_append,List.nil_append,queue,queue,
      GrowingWord.inside _ _ _ (by rw [length];exact hi),
      GrowingWord.inside _ _ _ (by rw [length];exact hi)]
  | cons p ys ih =>
    rcases p with ⟨c,e⟩
    rw [List.cons_append,List.cons_append,queue,queue,List.length_cons]
    have a := append_same (command (nandCode c)) (preload_same e ih)
    rwa [length,show 228+(13+(241*ys.length+228))=241*(ys.length+1)+228 by omega] at a

theorem target_same (x : Bool) (ys xs zs : Records) (b d z : Bool) (w : Stream) :
    Same (2+241*ys.length+228)
      (beginTape x (ys++(b,d)::xs) w) (beginTape x (ys++(b,z)::zs) w) := by
  rw [Nat.add_assoc]
  apply append_same [two,three]
  have h := queue_same ys xs zs b d z w
  cases x with
  | true => exact h
  | false =>
    have g : Same (241*ys.length+228)
        (undo (queue w (ys++(b,d)::xs))) (undo (queue w (ys++(b,z)::zs))) := by
      have s (a : Tape) : undo a = dec .reflect a := by
        funext i;cases i <;> rfl
      rw [s,s]
      exact h.decode .reflect
    exact g.encode .complement

private theorem realize_same (h : Same n u v) (i : Int) (hi : -2*n<i) :
    realize u i = realize v i := by
  have a (k : Nat) (lt : k<n) : basePair u k = basePair v k := by
    have e : Same (n-k) (recover u k) (recover v k) := by
      induction k with
      | zero => exact h
      | succ k ih =>
        intro j hj
        have f := (ih (by omega)).decode .reflect (1+j) (by omega)
        rw [Nat.add_comm 1] at f
        rw [recover,recover,inward,inward,drop,drop,Nat.add_comm 1,undo,undo]
        exact f
    exact e _ (by omega)
  rw [realize,realize]
  by_cases gt : i>0
  · rw [if_pos gt,if_pos gt]
  rw [if_neg gt,if_neg gt]
  dsimp only
  rw [a _ (by omega)]

theorem approach (x : Bool) (ys xs zs : Records) (b d z : Bool) (w : Stream)
    (t : Nat) (i : Int) (hi : -2*((2+241*ys.length+228:Nat):Int)+t<i) :
    run (installRow x (ys++(b,d)::xs) w) t i =
    run (installRow x (ys++(b,z)::zs) w) t i :=
  light_cone (fun j lo _ => realize_same (target_same x ys xs zs b d z w) j (by omega))

private theorem left_side {r q : Row} {a : Int} {t : Tape} {d z : Bool}
    (h : readAt r a = GrowingWord.put (true,d) t)
    (g : readAt q a = GrowingWord.put (true,z) t)
    (i : Int) (hi : i≤a) : q i = Forward.put r a z i := by
  have x := congrFun h 0
  have y := congrFun g 0
  simp only [readAt,run,Int.natCast_zero,Int.sub_zero,GrowingWord.put,Prod.mk.injEq] at x y
  by_cases eq : i=a
  · rw [eq,Forward.put,if_pos rfl,y.2]
  rw [Forward.put,if_neg eq]
  by_cases l : i=a-1
  · rw [l,y.1,x.1]
  have f : recover (readAt q a) 1 = recover (readAt r a) 1 := by
    rw [g,h,recover,recover,recover,recover]
    funext j
    rw [inward,inward,drop,drop,Nat.add_comm 1,undo,undo,GrowingWord.put,GrowingWord.put]
    cases j <;> rfl
  rw [recover_read,recover_read] at f
  exact read_injective f _ (by omega)

theorem one_site (x : Bool) (ys xs : Records) (b d z : Bool) (w : Stream) :
    let r := installRow x (ys++(b,d)::xs) w
    let q := installRow x (ys++(b,z)::xs) w
    let m := 2+241*ys.length+228
    let s := 89*ys.length+83
    run q (s+m) = Forward.put (run r (s+m)) (↑s-↑m) z := by
  let m := 2+241*ys.length+228
  let s := 89*ys.length+83
  have e (a : Bool) :
      readAt (run (installRow x (ys++(b,a)::xs) w) (s+m)) (↑s-↑m) =
        GrowingWord.put (true,a) (supply (feed (queue w xs))) := by
    have h := (Stage.pre (installed _ _ _).1 (stageAt x ys xs b a w)).tail
    funext i
    exact (tailAt _ _ _ i).symm.trans (congrFun h i)
  funext i
  by_cases le : i≤(s:Int)-m
  · exact left_side (e d) (e z) i le
  rw [Forward.put,if_neg (show i≠(s:Int)-m by omega)]
  exact approach _ _ _ _ _ _ _ _ _ _ (by unfold m at *;omega)

end Rule30.Diagonal.Packets
