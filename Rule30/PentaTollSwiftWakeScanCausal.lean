import Rule30.PentaTollSwiftWakeScanTime

/-!
The same first pair depends on every intervening transmission of
the leading slot. A single reversal at any one of those dates erases
both reports for an even slot. It erases the unequal-pair signal for
an odd slot. Arbitrarily many actual Rule 30 changes can intervene
before the report. The comparison is always separate from the run.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
set_option Elab.async false
set_option maxHeartbeats 2200000

def change (x : Row) (s k : Nat) := flip (run x s) (↑s-↑k)

variable {x y : Row} {k s t : Nat}

theorem input {w : List Bool} (g : w[k]?.getD false=true)
    (l : ∀ i,i<k → w[i]?.getD false=false) :
    Rightmost (machine.row w) (row []) (-↑k) := by
  constructor
  · rw [Stream.literal,g,Reach.zeroPrefix _ (by omega)];decide
  intro i b
  by_cases u : 0<i
  · rw [built];exact strict (mark w) (mark []) _ u
  rw [show i= -(↑(-i).toNat:Int) by omega,Stream.literal,l _ (by omega),
    Reach.zeroPrefix _ (by omega)]

theorem physical (v : Rightmost x (row []) (-↑k)) (s : Nat) :
    Rightmost (run x s) (run (row []) s) (↑s-↑k) := by
  have g := v.after s
  rwa [show -(↑k:Int)+↑s=↑s-↑k by omega] at g

theorem matching (v : Rightmost x (row []) (-↑k)) (l : s≤t) {i : Int}
    (b : ↑t-↑k≤i) : run (change x s k) (t-s) i=run (row []) t i := by
  have g := physical v s
  have a (j : Int) (p : ↑s-↑k≤j) : change x s k j=run (row []) s j := by
    by_cases r : j=↑s-↑k
    · rw [r,change,flip,if_pos rfl]
      exact (show ∀ a b : Bool,a≠b → (!a)=b by decide) _ _ g.1
    rw [change,flip,if_neg r,g.2 _ (by omega)]
  have e : run (change x s k) (t-s) i=run (run (row []) s) (t-s) i :=
    light_cone (fun _ r _ => a _ (by omega))
  rwa [←run_add,Nat.add_sub_of_le l] at e

theorem erased (v : Rightmost x (row []) (-↑k)) (l : s≤date k) :
    (∀ t,s≤t → t<date k → ¬heard (change x s k) s t) ∧
    (heard (change x s k) s (date k) ↔ heard (change x s k) s (date k+1)) ∧
    (k%2=0 → ¬heard (change x s k) s (date k)) := by
  obtain ⟨a,b,c⟩ := dates k
  have f := old k
  constructor
  · intro t q r g
    rw [heard,matching v q (Int.le_of_lt (ahead r))] at g
    exact dark _ g
  obtain ⟨u,r,z⟩ := f
  constructor
  · rw [heard,heard,a,b,show date k+1-s=date k-s+1 by omega,run_add,sent,
      matching v l (i:=site (first k)+1) (by omega),
      matching v l (i:=site (first k)+2) (by omega),r,z]
    simp
  intro p g
  rw [heard,a,matching v l (by omega),u] at g
  contradiction

theorem live (v : Rightmost x (row []) (-↑k)) :
    (∀ t,t<date k → ¬fires x t) ∧
    (if k%2=0 then fires x (date k) ∧ fires x (date k+1)
    else (fires x (date k) ↔ ¬fires x (date k+1))) := by
  have a := physical v 0
  have r := pulse a (by omega)
  simp only [run,heard,Nat.sub_zero] at r
  exact ⟨fun t b => prior a (by omega) b,r⟩

theorem changing (h : Mark x) (v : Rightmost x (row []) (-↑k))
    (p : k%2=0) (s : Nat) (l : s+gap k+k≤date k) :
    ∃ j,s≤j ∧ j<s+gap k ∧ read x (j+1) k≠read x j k ∧
      run (flip (run x (j+k)) j) 2 j≠read x j (k+2) ∧
      ∀ t,j+k≤t → t≤date k+1 → ¬heard (change x (j+k) k) (j+k) t := by
  obtain ⟨j,a,b,g,d⟩ := gate h k s
  obtain ⟨q,u,z⟩ := erased (s:=j+k) v (by omega)
  refine ⟨j,a,b,g,d,fun t w r f => ?_⟩
  by_cases e : t<date k
  · exact q t w e f
  by_cases y : t=date k
  · rw [y] at f;exact z p f
  rw [show t=date k+1 by omega] at f
  exact z p (u.mpr f)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
