import Rule30.WatchHeadChoice

/-!
Check the selector, the stored value, and the preserved neighbor
independently. The ordinary rounds in WatchHeadChoice require none
of these diagnostic edits. All below-register payloads remain free.
-/
namespace Rule30.HeadChoice
open Ruler (frame add origin)

def put (x : Row) (j : Int) (v : Bool) : Row := fun k => if k=j then v else x k

variable {m : Layout} {s : State} {x : Row}

theorem Ready.selector (h : Ready m s x) (v : Bool) :
    Ready m { s with a := v } (put x (control m) v) := by
  intro i
  rw [shape,put,←h i,shape]
  by_cases f : -9+↑i=control m
  · have q : 2<i := by cases m <;> simp only [control] at f <;> omega
    rw [if_pos f,if_neg (show i≠0 by omega),if_neg (show i≠1 by omega),
      if_neg (show i≠2 by omega),if_pos f]
  simp [f]

theorem Ready.y (h : Ready m s x) (v : Bool) :
    Ready m { s with y := v } (put x (-7) v) := by
  intro i
  rw [shape,put,←h i,shape]
  by_cases a : i=2
  · subst i;rfl
  simp [a,show -9+↑i≠(-7:Int) by omega]

theorem Ready.z (h : Ready m s x) (v : Bool) :
    Ready m { s with z := v } (put x (-8) v) := by
  intro i
  rw [shape,put,←h i,shape]
  by_cases a : i=1
  · subst i;rfl
  simp [a,show -9+↑i≠(-8:Int) by omega]

/-- Either selector value works while every other cell stays fixed. -/
theorem Ready.choose (h : Ready m s x) (v : Bool) :
    let r := frame (put x (control m) v) (ticks m)
    r (chosen v)=(!x (chosen v)) ∧ r (chosen (!v))=x (chosen (!v)) := by
  have u := (h.selector v).write.2
  cases m <;> cases v <;> exact u

/-- A single change of the just-written data influences the next read.
Changing the neighbor alone has no effect on that read. -/
theorem Ready.dependency (h : Ready m s x) (v : Bool) :
    let y := frame x (ticks m)
    let j := chosen (x (control m))
    let k := chosen (!x (control m))
    let t := lag m (advance m s)
    frame (put y j v) t (-9)=(y (-9) ^^ v) ∧
    frame (put y k v) t (-9)=(y (-9) ^^ y j) := by
  dsimp only
  rw [h.fields.1]
  obtain ⟨a,b,c,d⟩ := s
  cases a
  · cases m <;> exact ⟨(h.step.z v).read,(h.step.y v).read⟩
  cases m <;> exact ⟨(h.step.y v).read,(h.step.z v).read⟩

/-- The survivor and the new result can be varied simultaneously,
without changing the physical input accumulator or the controller. -/
theorem Ready.independent (h : Ready m s x) (u v : Bool) :
    let y := frame x (ticks m)
    let j := chosen (x (control m))
    let k := chosen (!x (control m))
    let z := put (put y j u) k v
    frame z (lag m (advance m s)) (-9)=(y (-9) ^^ u) := by
  dsimp only
  rw [h.fields.1]
  obtain ⟨a,b,c,d⟩ := s
  cases a
  · cases m <;> exact ((h.step.z u).y v).read
  cases m <;> exact ((h.step.y u).z v).read

theorem four (m : Layout) (s : State) : runState m s 4=s := by
  obtain ⟨a,b,c,d⟩ := s
  cases m <;> decide +revert +kernel

theorem Ready.reset (h : Ready m s x) : Ready m s (frame x (ticks m*4)) := by
  have v := h.forever 4
  rwa [four] at v

/-- All earlier rays return. Every finite width of the remaining
payload also returns after a sufficient power of two. -/
theorem Ready.restore (h : Ready m s x) (n : Nat) (j : Int) (hj : -10-↑n<j) :
    frame x (ticks m*4*2^n) j=x j := by
  have g : ∀ k<0, Cascade.frame x (-10) (0+ticks m*4) k=
      Cascade.frame x (-10) 0 k := by
    intro k hk
    have q := (h.reset (-1-k).toNat).symm.trans (h (-1-k).toNat)
    rw [show -9+↑(-1-k).toNat= -10-k by omega] at q
    simpa [Cascade.frame,frame,run,show -10+↑(ticks m)*4-k= -10-k+↑(ticks m)*4
      by omega] using q
  have u := Cascade.repeat_from_tail x _ _ _ g n 0 (-10-j) (by omega)
  rw [Nat.zero_add,Nat.zero_add,Cascade.frame,Cascade.frame,
    show -10+↑(ticks m*4*2^n:Nat)-(-10-j)=j+↑(ticks m*4*2^n:Nat) by omega,
    show -10+↑(0:Nat)-(-10-j)=j by omega] at u
  exact u

end Rule30.HeadChoice
