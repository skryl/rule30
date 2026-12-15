import Rule30.ForwardLoomForgeDriveFeed

/-! The gate and the links have all-time equations. Every station
is active on its own local patterns. These equations apply even
when no queue readout is being made. -/
namespace Rule30.ForwardLoom.Forge.Drive

variable {w : Word} (q : Unmarked w)
include q

theorem transfer (p : Int) (t : Nat) :
    let x := run (board w) t
    let z := run x 51
    (inlet x p=[] ∧ fresh z p=[] ∧ ¬Active z p) ∨
    (inlet x p=[false,true] ∧ fresh z p=[odd w.length,true] ∧
      (alarm.fires (atPort z p) ↔ odd w.length=true) ∧
      (valid.fires (atPort z p) ↔ odd w.length=false)) := by
  dsimp only
  rw [←run_add,board,entered,←board]
  by_cases h : Ticket w p (t+51)
  · right
    obtain ⟨l,r⟩ := lights q p (t+51)
    rw [and_iff_right h] at l r
    refine ⟨?_,?_,r,l⟩ <;>
      obtain ⟨k,e,i,g,u⟩ := h <;> rw [e]
    · exact (live_pair q g u).1
    exact (live_pair q g u).2
  left
  have a := (not_congr (ready q p (t+51))).mpr h
  have z (b : Bool) := (not_congr (nonempty b _ _)).mpr a
  simp at z
  exact ⟨z.1,z.2,a⟩

theorem ordinary_loop (h : w.length%2=0) (p : Int) (t : Nat) :
    fresh (run (board w) t) p=prior (run (board w) t) p := by
  have z : checkWord alarm (atPort (run (board w) t) p)=false := by
    rw [Bool.eq_false_iff,ne_eq,confirms,(lights q _ _).2]
    simp [odd,h]
  have y : oldSite p false=firstSite p false := by
    simp [oldSite,firstSite,tip,entrance]
    omega
  simp [fresh,prior,collect,z,y]

omit q in
theorem channel (s : Line) (p : Int) (c t : Nat) :
    prior (run (row s) (t+period*c)) (p+↑c)=prior (run (row s) t) p := by
  have v (i : Int) : run (row s) (t+period*c) (port (p+↑c)+i)=
      run (row s) t (port p+i) := by
    rw [show period*c=17*(16*c) by unfold period;omega,advance]
    congr 1
    unfold port
    omega
  have a : atPort (run (row s) (t+period*c)) (p+↑c)=atPort (run (row s) t) p := by
    funext i
    exact v i
  have b (f : Bool) : tip (p+↑c) f=port (p+↑c)+(if f then 0 else 64) ∧
      tip p f=port p+(if f then 0 else 64) := by
    cases f <;> simp [tip,entrance]
  simp only [prior,collect,a,Bool.false_eq_true,if_false,oldSite,(b _).1,(b _).2,
    Int.add_sub_assoc,v]

theorem handoff (h : w.length%2=0) (p : Int) (c t : Nat) (l : 0<c) :
    let x := run (board w) t
    inlet (run x (period*c-51)) (p+↑c)=fresh x p := by
  dsimp only
  rw [←run_add,ordinary_loop q h,board,entered,
    show t+(period*c-51)+51=t+period*c by unfold period;omega,channel]

end Rule30.ForwardLoom.Forge.Drive
