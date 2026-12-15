import Rule30.WatchHeadFuseClock

/-!
Two exact tests on the same unedited rows. At site zero the
first hit can be arbitrarily late. If allowed to search all
positions, the same word always appears at tick fifteen on
positive inputs. These are distinct time statements.
-/
namespace Rule30.HeadFuse
open Packet Ruler

def fixed : Detector := ⟨0,word,by simp [word]⟩
def anywhere : Cook.Marker := ⟨.space,word,by simp [word]⟩
def time (n : Nat) := 240*n+15

theorem present (x : Row) (t : Nat) (j : Int) :
    anywhere.present x t j ↔ Has (frame x t) (j-↑t) 14 marker := by
  rw [anywhere,Cook.Marker.space]
  constructor
  · intro h k a
    have e := h ⟨k,by simp [word,a]⟩
    simpa only [word,List.get_eq_getElem,List.getElem_ofFn,frame,show j-↑t+↑k+↑t=j+↑k by omega] using e.symm
  intro h k
  have e := h k.val (by simpa [word] using k.isLt)
  simpa only [word,List.get_eq_getElem,List.getElem_ofFn,frame,show j-↑t+↑k.val+↑t=j+↑k.val by omega] using e.symm

theorem sight (x : Row) (t : Nat) :
    fixed.fires (run x t) ↔ Has (frame x t) (-↑t) 14 marker := by
  rw [←Int.zero_sub,←present]
  rfl

theorem early (p : Track) (t : Nat) (h : t<15) (j : Int) :
    ¬anywhere.present (row p) t j :=
  fun e => clean p t h _ ((present _ _ _).mp e)

theorem quiet (p : Track) (n : Nat) (h : Ready p n)
    (t : Nat) (l : t<time n) : ¬fixed.fires (run (row p) t) := by
  rw [sight]
  exact exclusive _ _ h _ _ (by unfold ray time at *;omega)

theorem first (p : Track) (n : Nat) (h : Ready p n) (a : (p n).high=true) :
    fixed.fires (run (row p) (time n)) ∧
    ∀ t<time n,¬fixed.fires (run (row p) t) := by
  refine ⟨?_,quiet p n h⟩
  rw [sight,show -(time n:Int)=ray n by unfold time ray;omega,
    show time n=30*(8*n)+15 by unfold time;omega]
  exact emitted p n h a (8*n)

theorem exactTime (p : Track) (i : Int) (a : (p i).high=true) :
    anywhere.present (row p) 15 (ray i+15) ∧
    ∀ t<15,∀ j,¬anywhere.present (row p) t j := by
  refine ⟨?_,early p⟩
  rw [present,show ray i+15-↑(15:Nat)=ray i by omega]
  exact trip _ _ a

theorem returns (p : Track) (h : ∀ i,(p i).high=false) :
    frame (row p) 15=row p := by
  funext j
  exact above p (slot j+1) (fun i _ => h i) j (by unfold ray slot;omega)

theorem dark (p : Track) (h : ∀ i,(p i).high=false) (t : Nat) (j : Int) :
    ¬anywhere.present (row p) t j := by
  rw [present]
  exact exclusive p (slot (j-↑t)+1) (fun i _ => h i) t _ (by unfold ray slot;omega)

theorem firing (p : Track) :
    anywhere.eventually (row p) ↔ ∃ i,(p i).high=true := by
  constructor
  · rintro ⟨t,j,a⟩
    apply Classical.byContradiction
    intro e
    exact dark p (fun i => by
      cases b : (p i).high with
      | false => rfl
      | true => exact False.elim (e ⟨i,b⟩)) _ _ a
  rintro ⟨i,a⟩
  exact ⟨_,_,(exactTime p i a).1⟩

abbrev Tape := Nat → Pair
def load (q : Tape) : Track := fun i => if i<0 then idle else q i.toNat

theorem positive (q : Tape) (n : Nat) : load q n=q n := by rw [load,if_neg (by omega),show (n:Int).toNat=n by omega]
theorem lower (q : Tape) (i : Int) (h : i<0) : (load q i).high=false := by
  rw [load,if_pos h];rfl

theorem ready (q : Tape) (n : Nat) (h : ∀ k<n,(q k).high=false) : Ready (load q) n := by
  intro i l
  by_cases e : i<0
  · exact lower _ _ e
  rw [load,if_neg e]
  exact h _ (by omega)

theorem earliest (q : Tape) (m : Nat) (a : (q m).high=true) :
    ∃ n,n≤m ∧ Ready (load q) n ∧ (load q n).high=true := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : ∃ k,k<m ∧ (q k).high=true
    · obtain ⟨k,l,b⟩ := e
      obtain ⟨n,c,d,f⟩ := ih k l b
      exact ⟨n,by omega,d,f⟩
    refine ⟨m,Nat.le_refl _,ready _ _ ?_,by rw [positive,a]⟩
    intro k l
    cases b : (q k).high with
    | false => rfl
    | true => exact False.elim (e ⟨k,l,b⟩)

theorem stationary (q : Tape) :
    fixed.eventually (row (load q)) ↔ ∃ n,(q n).high=true := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,a⟩ := (firing (load q)).mp ⟨t,0,h⟩
    rw [load] at a
    split at a
    · contradiction
    exact ⟨_,a⟩
  rintro ⟨m,a⟩
  obtain ⟨n,_,h,b⟩ := earliest _ _ a
  exact ⟨_,(first _ _ h b).1⟩

end Rule30.HeadFuse
