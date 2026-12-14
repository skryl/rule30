import Rule30.QuickEchoReplay

/-!
A word model of a safe controller at any tick, with exact translations
for a physical single-site comparison and for the first selected tag.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay
open Return (Safe start resume half)

variable {x y k n t : Nat} {u w : Row} {v : Bool}

theorem safe_edge (h : Safe x) (t : Nat) (p : (4+t)%8=7) :
    run (start x) t 1=false := by
  by_cases lo : t<4
  · rw [show t=3 by omega,h.run_half (by decide),edge]
    exact h.1
  let q := (t-4)/8
  rw [show t=4+(8*q+7) by unfold q;omega,run_add,h.entry.1,h.2.phase _ _ (by decide),edge]
  exact (h.2.stable q).at7.1

theorem drive (h : Safe x) (t : Nat) :
    run (start x) t=state (4+t) (half x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,one,half,←Nat.add_assoc]
    intro p
    have a := safe_edge h _ p
    rw [ih,edge] at a
    exact a

theorem boundary (h : Safe x) (p : t%8=0) : run (start x) t=start (half x t) := by
  rw [drive h,start]
  funext i
  simp only [state,wall,show (4+t)%8=4%8 by omega]

def set (x k : Nat) (v : Bool) := if x.testBit k=v then x else x ^^^ 2^k
def putAt (u : Row) (j : Int) (v : Bool) : Row := fun i => if i=j then v else u i

theorem set_bit (x k : Nat) (v : Bool) (i : Nat) :
    (set x k v).testBit i=if i=k then v else x.testBit i := by
  rw [set]
  by_cases a : i=k
  · subst i
    cases e : x.testBit k <;> cases v <;> simp [e,Nat.testBit_xor,Nat.testBit_two_pow]
  split <;> simp [a,Ne.symm a,Nat.testBit_xor,Nat.testBit_two_pow]

theorem putAt_same (u : Row) (j : Int) : putAt u j (u j)=u := by
  funext i
  rw [putAt]
  split
  · next a => rw [a]
  rfl

theorem patch (x k : Nat) (v : Bool) :
    putAt (start x) (1+↑k) v=start (set x k v) := by
  funext j
  by_cases p : j≤0
  · rw [putAt,if_neg (by omega),start,start,left _ _ p,left _ _ p]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [putAt,start,start,right,right,set_bit]
  simp
  split <;> split <;> first | rfl | omega

def test (x n : Nat) (v : Bool) :=
  search (fun z d => data z==v && d==n) (resume x) 5 (n/8+1)

theorem report (h : Safe x) (a : test x n v=true) : First (start x) n v := by
  obtain ⟨i,_,e,b,c⟩ := sound a
  obtain ⟨d,m⟩ := (Bool.and_eq_true _ _).mp b
  have f := receipt h e c
  rw [beq_iff_eq.mp d,beq_iff_eq.mp m] at f
  exact f

def Same (u w : Row) (n : Nat) := ∀ i≤(n:Int), u i=w i

theorem Same.trans (h : Same u w n) {r : Row} (a : Same w r n) : Same u r n :=
  fun i hi => (h i hi).trans (a _ hi)

theorem Same.symm (h : Same u w n) : Same w u n := fun i hi => (h i hi).symm

theorem Same.cut (h : Same u w n) (l : k≤n) : Same u w k :=
  fun i hi => h i (by omega)

theorem Same.flow (h : Same u w n) (l : t+k≤n) : Same (run u t) (run w t) k :=
  fun i hi => light_cone (fun j _ hj => h j (by omega))

theorem Same.change (h : Same u w n) (j : Int) (v : Bool) :
    Same (putAt u j v) (putAt w j v) n := by
  intro i hi
  rw [putAt,putAt,h _ hi]

theorem Same.safe (h : Same (start x) (start y) n) (l : 7≤n) (a : Safe y) : Safe x := by
  have f : Agree x y 7 := by
    intro i hi
    have p := h (1+↑i) (by omega)
    rwa [start,start,right,right] at p
  have u : ∀ k, k≤4 → Agree (half x k) (half y k) (7-k) := by
    intro z
    induction z with
    | zero => exact fun _ => f
    | succ z ih =>
      intro e
      rw [half,half]
      apply Agree.tick
      rw [show 7-(z+1)+1=7-z by omega]
      exact ih (by omega)
  exact ⟨(u 3 (by decide) 0 (by decide)).trans a.1,(u 4 (by decide)).ready (by decide) a.2⟩

theorem Same.report (h : Same (start x) (start y) n) (l : t+8≤n) (a : Safe y)
    (b : test y t v=true) : First (start x) t v :=
  (Relay.report a b).transfer (h.safe (by omega) a) (fun i hi => h i (by omega))

end Rule30.Quick.Dispatch.Feed.Relay
