import Rule30.LampStopBorrowBell

/-!
The same three sites report every positive borrow exactly once.
The proof includes the transient after a match, and the last three
ticks before the next pair arrives. No phase filter is required.
-/
namespace Rule30.LampStop.Borrow.Bell
open HiddenTile.Restart (Bar)

def triple (x : Row) := (x (-3),x (-2),x (-1))
def pulse := (false,false,true)

theorem pattern (x : Row) : detector.fires x ↔ triple x=pulse := by
  rw [fires]
  simp [triple,pulse]

private def update (v : Bool × Bool × Bool) (c : Bool) :=
  (localRule true v.1 v.2.1,localRule v.1 v.2.1 v.2.2,localRule v.2.1 v.2.2 c)

private theorem table : ∀a b u v w r s : Bool,
    let t := update (b,false,false) a
    let y := update t u
    let z := update y v
    let f := update z w
    let g := update f (if carry a b then false else r)
    let h := update g s
    t=(!b,b,a) ∧ y.2.1=(!carry a b) ∧ t≠pulse ∧
    (y=pulse ↔ carry a b=true) ∧ z≠pulse ∧ f≠pulse ∧ g≠pulse ∧
    h.1=false ∧ h.2.1=true := by decide +kernel

variable {x y : Row} {a b : Bool}

theorem Block.early (p : Block x a b) :
    triple (run x 1)=(!b,b,a) ∧ run x 2 (-2)=(!carry a b) ∧
    triple (run x 1)≠pulse ∧ (triple (run x 2)=pulse ↔ carry a b=true) ∧
    triple (run x 3)≠pulse ∧ triple (run x 4)≠pulse ∧ triple (run x 5)≠pulse ∧
    run x 6 (-3)=false ∧ run x 6 (-2)=true := by
  have eq (t : Nat) (l : t<6) :
      triple (run x (t+1))=update (triple (run x t)) (run x t 0) := by
    have k : run x t (-4)=true := by
      simpa only [Nat.zero_add] using p.bar.move (by decide) t (-4) (by omega) (by decide)
    change (localRule (run x t (-4)) (run x t (-3)) (run x t (-2)),_,_)=_
    rw [k];rfl
  have e : triple (run x 0)=(b,false,false) := by rw [run,triple,p.second,p.mid,p.low]
  have k : (if carry a b then false else run x 4 0)=run x 4 0 := by
    split
    next l =>
      obtain ⟨u,v⟩ : a=true ∧ b=false := by simpa [carry] using l
      have f : run x 1 0=true := by
        change localRule (x (-1)) (x 0) (x 1)=true
        rw [p.first,p.low,u];rfl
      have r : run x 1 (-1)=true := by
        change localRule (x (-2)) (x (-1)) (x 0)=true
        rw [p.first,p.low,p.mid,u];rfl
      have j : run x 2 0=false := by
        change localRule (run x 1 (-1)) (run x 1 0) (run x 1 1)=false
        rw [r,f];rfl
      have m : triple (run x 2)=pulse := by
        rw [eq 1 (by decide),eq 0 (by decide),e,show run x 0 0=a from p.first,f,u,v];rfl
      have w : run x 2 (-1)=true := congrArg (fun z => z.2.2) m
      have i : run x 3 (-1)=true := by
        change localRule (run x 2 (-2)) (run x 2 (-1)) (run x 2 0)=true
        rw [show run x 2 (-2)=false from congrArg (fun z => z.2.1) m,w];rfl
      change false=localRule (run x 3 (-1))
        (localRule (run x 2 (-1)) (run x 2 0) (run x 2 1))
        (localRule (run x 2 0) (run x 2 1) (run x 2 2))
      rw [i,w,j]
      cases run x 2 1 <;> rfl
    rfl
  have z := table a b (run x 1 0) (run x 2 0) (run x 3 0) (run x 4 0) (run x 5 0)
  dsimp only at z
  rw [k] at z
  change triple (run x 1)=(!b,b,a) ∧ (triple (run x 2)).2.1=(!carry a b) ∧
    triple (run x 1)≠pulse ∧ (triple (run x 2)=pulse ↔ carry a b=true) ∧
    triple (run x 3)≠pulse ∧ triple (run x 4)≠pulse ∧ triple (run x 5)≠pulse ∧
    (triple (run x 6)).1=false ∧ (triple (run x 6)).2.1=true
  rw [eq 5 (by decide),eq 4 (by decide),eq 3 (by decide),eq 2 (by decide),
    eq 1 (by decide),eq 0 (by decide),e,show run x 0 0=a from p.first]
  exact z

theorem Block.reset (p : Block x a b) : Bar x 6 (-21) (-2) := by
  obtain ⟨_,_,_,_,_,_,_,l,r⟩ := p.early
  intro i lo hi
  rcases show i≤ -4 ∨ i= -3 ∨ i= -2 by omega with e|rfl|rfl
  · exact p.bar.move (by decide) 6 i lo e
  · exact l
  exact r

theorem Block.late (p : Block x a b) (last : run x 28 (-1)=false)
    (t : Nat) (l : 6≤t) (u : t<28) : ¬detector.fires (run x t) := by
  rw [fires]
  rintro ⟨_,h,k⟩
  have hi : run x t (-2)=true := by
    by_cases e : t≤25
    · rw [show t=6+(t-6) by omega]
      exact p.reset.move (by decide) _ (-2) (by omega) (by decide)
    rcases show t=26 ∨ t=27 by omega with rfl|rfl
    · exact False.elim (Bool.false_ne_true
        ((show run x 26 (-1)=false from p.stripe 26 (by decide) (-1) (by decide) (by decide)).symm.trans k))
    have q : run x 27 0=true := p.stripe 27 (by decide) 0 (by decide) (by decide)
    change localRule (run x 27 (-2)) (run x 27 (-1)) (run x 27 0)=false at last
    rw [q,h] at last
    simp [localRule] at last
  simp [h] at hi

theorem report (h : Fits x (prepare a b y)) (e : y (-1)=false)
    (t : Nat) (l : t<28) :
    detector.fires (run x t) ↔ t=2 ∧ carry a b=true := by
  have p := block h
  by_cases g : 6≤t
  · have f := p.late ((restart h (-1) (by decide)).trans e) t g l
    simp [f,show t≠2 by omega]
  obtain ⟨_,_,n,o,r,s,u,_⟩ := p.early
  have z : triple (run x 0)≠pulse := by simp [run,triple,pulse,p.low]
  rw [pattern]
  rcases show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl <;> simp [z,n,o,r,s,u]

end Rule30.LampStop.Borrow.Bell
