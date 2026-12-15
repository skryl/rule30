import Rule30.TwoSixValveLearnRoad

/-!
The active clock runs from the previous acceptance. The
auxiliary clock is reset twice. Their gates and six current
target bits suffice to recover both launch and acceptance.
-/
namespace Rule30.Two.Six.Valve.Learn
open Ray.Field (Board Calibrated)
open Track (Line Port Valid Found First)
open Arithmetic (Tape)

def accepts (s : Board) (p : Crew) (w a n : Nat) (goal : Tape) (t : Nat) :=
  clock (sample s p (w-1)) w a (t-a) &&
    decide (∀ j : Fin n, sample s p (w+j.val) t=goal j.val)

def Request (s : Board) (p : Crew) (z : Cursor) (w a lag n : Nat) (goal : Tape) (t : Nat) :=
  ∃ b, Schedule (sample s p (w-2)) z w a lag b ∧ First (accepts s p w a n goal) b t

variable {s : Board} {p : Crew} {u : Port} {z : Line}
variable {n lag k t b : Nat} {goal : Tape}

theorem Active.physical (y : Active s p u z n lag t) {j : Nat} (l : u.width≤j+2)
    (d : j<u.width+n) (a : (if j<u.width then u.now else Track.launch u z lag)≤k)
    (e : k≤t) : sample s p j k=Pipe.live s (s.tap j) k := by
  rw [sample,y j l d k a e]

theorem Active.primary (h : Valid s u) (y : Active s p u z n lag t)
    (l : u.now≤k) (e : k≤t) :
    clock (sample s p (u.width-1)) u.width u.now (k-u.now)=true ↔
      2^u.width ∣ k-u.now := by
  by_cases b : u.width=0
  · simp [b,clock]
  have w := clock_local (x:=sample s p (u.width-1)) (y:=Pipe.live s (s.tap (u.width-1)))
    (a:=u.now) (k:=k-u.now) (fun _ a c => y.physical (by omega) (by omega)
      (by rw [if_pos (by omega)];exact a) (by omega)) u.width
  rw [w,clock_exact h.1]

theorem Active.secondary (h : Valid s u) (y : Active s p u z n lag t)
    (e : Track.launch u z lag≤t) :
    Schedule (sample s p (u.width-2)) (project z) u.width u.now lag (Track.launch u z lag) := by
  by_cases b : u.width=0
  · have x := scheduled h z lag
    simp only [b,Schedule,waitFor,if_true] at x ⊢
    exact x
  exact schedule_local h (fun _ l q => y.physical (by omega) (by omega)
    (by rw [if_pos (by omega)];exact l) (by omega))

theorem Active.trial (h : Valid s u) (f : Found s (u.width+n) z)
    (y : Active s p u z n lag t) (l : Track.launch u z lag≤k) (e : k≤t) :
    accepts s p u.width u.now n goal k=Track.check s z u n goal k := by
  have a : u.now≤k := by unfold Track.launch at l;omega
  have d (j : Fin n) : sample s p (u.width+j.val) k=Pipe.input s k (u.width+j.val) :=
    y.physical (by omega) (by omega) (by rw [if_neg (by omega)];exact l) e
  apply Bool.eq_iff_iff.mpr
  rw [accepts,Bool.and_eq_true,y.primary h a e,decide_eq_true_eq,h.trial f l]
  simp only [d]
  exact ⟨fun v => ⟨v.1,fun j m => v.2 ⟨j,m⟩⟩,fun v => ⟨v.1,fun j => v.2 _ j.isLt⟩⟩

theorem Active.request (h : Valid s u) (f : Found s (u.width+n) z)
    (y : Active s p u z n lag t)
    (e : First (Track.check s z u n goal) (Track.launch u z lag) t) :
    Request s p (project z) u.width u.now lag n goal t := by
  refine ⟨_,y.secondary h e.1,e.1,(y.trial h f e.1 (Nat.le_refl _)).trans e.2.1,?_⟩
  intro j l g
  rw [y.trial h f l (by omega)]
  exact e.2.2 j l g

theorem Request.unique {z : Cursor} (x : Request s p z u.width u.now lag n goal t)
    (y : Request s p z u.width u.now lag n goal b) : t=b := by
  obtain ⟨_,a,k⟩ := x
  obtain ⟨_,l,v⟩ := y
  rw [a.unique l] at k
  exact k.unique v

end Rule30.Two.Six.Valve.Learn
