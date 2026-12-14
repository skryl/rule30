import Rule30.PacketSupplyRead

/-!
Change one scheduled target in the program. Just before its write
the two physical rows differ only at that target, even though the
unread stream is infinite.
-/
namespace Rule30.Diagonal.Packets.Supply
open Sections
open GrowingWord (put two three)

variable {u v : Tape} {p q : Program} {r y : Row} {i k n : Nat}

theorem prepare (x : Bool) (h : Same n u v) :
    Same n (updateTail x u) (updateTail x v) := by
  cases x with
  | true => exact h
  | false =>
    have s (a : Tape) : undo a = dec .reflect a := by funext j;cases j <;> rfl
    change Same n (enc .complement (undo u)) (enc .complement (undo v))
    rw [s,s]
    exact (h.decode _).encode _

theorem shared (h : ∀ j, j<k → p (i+j)=q (i+j)) (a : (p (i+k)).1=(q (i+k)).1) :
    Same (241*k+228) (material p i) (material q i) := by
  induction k generalizing i with
  | zero =>
    rw [unfold_material p i,unfold_material q i,sendWord,sendWord]
    intro j hj
    rw [GrowingWord.inside _ _ _ (by rw [length];exact hj),
        GrowingWord.inside _ _ _ (by rw [length];exact hj)]
    exact congrArg (fun b => (command (nandCode b))[j]'(by rw [length];exact hj)) a
  | succ k ih =>
    rw [unfold_material p i,unfold_material q i,show p i=q i from h 0 (by omega),
      show 241*(k+1)+228=241+(241*k+228) by omega]
    apply preserve
    apply ih
    · intro j hj
      rw [show i+1+j=i+(j+1) by omega]
      exact h _ (by omega)
    · rwa [show i+1+k=i+(k+1) by omega]

theorem same_right (g : Blank r) (f : Blank y)
    (h : Same n (pairAt r 0) (pairAt y 0)) (t : Nat) (b : Int) (le : n≤t)
    (hi : (t:Int)-2*n<b) : run r t b = run y t b := by
  by_cases lt : (t:Int)<b
  · have a := g.leading t (b+t) (by omega)
    have c := f.leading t (b+t) (by omega)
    simpa only [Carrier.ray,Int.add_sub_cancel] using a.trans c.symm
  let j := (↑t-b).toNat/2
  have a := h.many (t-j) j (by unfold j;omega)
  rw [← Sweep.orbit g,← Sweep.orbit f,Nat.zero_add,Sweep.physical,Sweep.physical,
    show t-j+j=t by unfold j;omega,Prod.mk.injEq] at a
  have e : b=(↑t:Int)-2*j ∨ b=(↑t:Int)-2*j-1 := by unfold j;omega
  rcases e with e|e
  · rw [e,a.2]
  · rw [e,a.1]

theorem same_left {d z : Bool} {a : Int}
    (h : readAt r a = put (true,d) u)
    (g : readAt y a = put (true,z) u)
    (i : Int) (hi : i≤a) : y i = Forward.put r a z i := by
  have x := congrFun h 0
  have w := congrFun g 0
  simp only [readAt,run,Int.natCast_zero,Int.sub_zero,put,Prod.mk.injEq] at x w
  by_cases eq : i=a
  · rw [eq,Forward.put,if_pos rfl,w.2]
  rw [Forward.put,if_neg eq]
  by_cases l : i=a-1
  · rw [l,w.1,x.1]
  have f : recover (readAt y a) 1 = recover (readAt r a) 1 := by
    rw [g,h,recover,recover,recover,recover]
    funext j
    rw [inward,inward,drop,drop,Nat.add_comm 1,undo,undo,put,put]
    cases j <;> rfl
  rw [recover_read,recover_read] at f
  exact read_injective f _ (by omega)

theorem same_material (h : ∀ j, i≤j → p j = q j) : material p i = material q i := by
  funext j
  exact shared (k:=j) (fun _ _ => h _ (by omega)) (congrArg Prod.fst (h _ (by omega)))
    j (by omega)

theorem replacement (x : Bool) (h : ∀ j, j≠k → p j=q j) (a : (p k).1=(q k).1) :
    run (row q x) (330*k+311) =
      Forward.put (run (row p x) (330*k+311)) (-2-152*k-145) (q k).2 := by
  let s := 89*k+83
  let m := 2+241*k+228
  have e (w : Program) :
      readAt (run (seed w x) (s+m)) (↑s-↑m) =
        put (true,(w k).2) (supply (feed (material w (k+1)))) := by
    have u := (Stage.pre (blank w x) (operations w x k)).tail
    funext i
    exact (tailAt _ _ _ i).symm.trans (congrFun u i)
  have f : Same m (pairAt (seed q x) 0) (pairAt (seed p x) 0) := by
    rw [seed,seed,realize_all,realize_all,data,data,
        show m=2+(241*k+228) by unfold m;omega]
    apply append_same [two,three]
    apply prepare
    apply shared
    · intro j hj;exact (h _ (by omega)).symm
    · simpa using a.symm
  rw [row,row,← run_add,← run_add,show 2+(330*k+311)=s+m by unfold s m;omega,
    show -2-152*(k:Int)-145=(↑s:Int)-m by unfold s m;omega]
  funext j
  by_cases le : j≤(s:Int)-m
  · have eq := e p
    rw [same_material (q:=q) (i:=k+1) (fun _ _ => h _ (by omega))] at eq
    exact same_left eq (e q) j le
  rw [Forward.put,if_neg (by omega)]
  exact same_right (blank _ _) (blank _ _) f _ _ (by omega) (by omega)

end Rule30.Diagonal.Packets.Supply
