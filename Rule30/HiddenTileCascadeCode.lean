import Rule30.HiddenTileThree

/-!
A finite patch between identical period-26 carriers. The data are
three initial labels and the distance in unary. All outputs below
are ordinary Rule 30 cells. Diagnostic rows vary a single cell at a
specified time and start a separate ordinary evolution.
-/
namespace Rule30.HiddenTile.Cascade
open Phase (start port transit)

theorem shared (n : Nat) (a b c : Bool) (i : Int) (v : port n-26≤i) :
    seed n a b c i=Phase.seed n a b i := by
  rw [seed,Phase.seed]
  split
  · rw [braid,braid,labels,Station.labels,if_pos (by omega),decide_eq_true (by omega),
      Bool.and_true]
  rfl

theorem inputs (n : Nat) (a b c : Bool) (i : Int) :
    (seed n false b c i≠seed n true b c i ↔ i=start n-2 ∨ i=start n-1) ∧
    (seed n a false c i≠seed n a true c i ↔ i=port n-2 ∨ i=port n-1) ∧
    (seed n a b false i≠seed n a b true i ↔ i=port n-28 ∨ i=port n-27) := by
  by_cases hi : port n-26≤i
  · simp only [shared n _ _ _ i hi,Phase.first,Phase.second,ne_eq,not_true_eq_false,
      false_iff,iff_self,true_and]
    omega
  have p : i<port n := by omega
  simp only [seed,if_pos p,braid,labels,if_neg (show (i-port n)/26≠ -1 by omega)]
  by_cases v : (i-port n)/26= -2
  · simp only [if_pos v,ne_eq,not_true_eq_false,false_iff,lane]
    have h := Phase.changed ⟨((i-port n)%26).toNat,by omega⟩
    change _ ∧ _ ∧ ((tile false).testBit _≠(tile true).testBit _ ↔ _)
    dsimp only at h
    rw [h]
    unfold port Phase.lip at *;omega
  simp only [if_neg v,ne_eq,not_true_eq_false,false_iff]
  unfold port Phase.lip at *;omega

def edge (n : Nat) := port n-52
def input (n : Nat) (a b c : Bool) := a::b::c::List.replicate n false
def patch (n : Nat) (a b c : Bool) :=
  List.ofFn fun i : Fin (start n+26-edge n).toNat => seed n a b c (edge n+↑i.val)

def code : Encoding where
  left := Phase.code.left
  right := Phase.code.right
  start := fun w => edge w.tail.tail.tail.length
  data := fun w => patch w.tail.tail.tail.length (w.head?.getD false)
    (w.tail.head?.getD false) (w.tail.tail.head?.getD false)

theorem encoded (n : Nat) (a b c : Bool) : code.row (input n a b c)=seed n a b c := by
  funext i
  rw [Encoding.row]
  simp only [code,input,List.tail_cons,List.head?_cons,Option.getD_some,List.length_replicate]
  split
  · rename_i hi
    rw [seed,if_pos (by unfold edge at hi;omega),braid,labels,if_neg (by unfold edge at hi;omega),
      if_neg (by unfold edge at hi;omega),lane]
    simp only [Phase.code,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    change (tile false).testBit _=(tile false).testBit _
    congr 1;unfold edge at *;omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,List.length_replicate]
    rw [show edge n+↑(i-edge n).toNat=i by omega]
  rename_i high
  simp only [patch,List.length_ofFn] at high
  have h : edge n<start n := by unfold edge port Phase.lip;omega
  rw [shared _ _ _ _ _ (by unfold edge port Phase.lip at *;omega),Phase.top _ _ _ _ (by omega)]
  simp only [Phase.code,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,patch]
  congr 1;omega

theorem sumTest (n : Nat) (a b c s : Bool) :
    Link (Phase.replace (run (seed n a b c) (transit n+11)) s) (select a b s) c := by
  obtain ⟨z,w⟩ := contact n a b c
  have h := pulse w s
  rw [←run_add] at h
  exact h

theorem ordinary (n : Nat) (a b c : Bool) :
    Link (run (seed n a b c) (transit n+11)) (!a && b) c := by
  have h := sumTest n a b c (a ^^ b)
  have value : run (seed n a b c) (transit n+11) 1=(a ^^ b) := (installed a b c n).add.2
  have keep (x : Row) (u : Bool) (v : x 1=u) : Phase.replace x u=x := by
    funext i
    rw [Phase.replace]
    split
    · subst i;exact v.symm
    rfl
  rw [keep _ _ value,show select a b (a ^^ b)=(!a && b) by cases a <;> cases b <;> rfl] at h
  exact h

theorem transport (n : Nat) (a b c : Bool) :
    let x := code.row (input n a b c)
    let t := transit n
    run x (t+11) 0=(a && b) ∧ run x (t+11) 1=(a ^^ b) ∧
    run x (t+23) (-2)=(!a && b) ∧ run x (t+32) (-4)=(!a && b && !c) ∧
    run (set (run x (t+23)) (-2) true) 9 (-4)=(!c) ∧
    ∀ s, Link (Phase.replace (run x (t+11)) s) (select a b s) c := by
  rw [encoded]
  obtain ⟨u,v,w⟩ := ordinary n a b c
  rw [←run_add] at u
  rw [←run_add,←run_add] at v
  rw [←run_add] at w
  have e := (installed a b c n).add
  exact ⟨e.1,e.2,u,v,w,sumTest n a b c⟩

end Rule30.HiddenTile.Cascade
