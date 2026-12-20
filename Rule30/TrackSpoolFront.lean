import Rule30.TrackSpoolCounter

/-! A leftward leading gate. At an observation boundary either host
can receive either bit by changing just site -2. After six ordinary
ticks both polarities are present at the new gate. All material to the
east of site 2 is arbitrary throughout. -/
namespace Rule30.TrackSpool.Front
open Window
set_option Elab.async false
set_option maxHeartbeats 1500000

structure Contact (x : Row) (v : Bool) : Prop where
  left : ∀ i : Int,i< -2 → x i=Pulse.base 0 i
  value : x (-2)=v
  wall : x (-1)=true
  rail : (x 0=true ∧ x 1=false ∧ x 2=false) ∨ (x 0=false ∧ x 1=true)

structure Gate (x : Row) (v : Bool) : Prop extends Contact x v where
  bit : x 0=v
  inverse : x 1=(!v)

variable {x : Row} {v : Bool}

theorem load (g : Contact x v) (a : Bool) : Contact (setAt x (-2) a) a := by
  constructor
  · intro i l
    rw [setAt,if_neg (by omega),g.left i l]
  · rfl
  · exact g.wall
  exact g.rail

private def three (a b c d e f g : Bool) :=
  localRule
    (localRule (localRule a b c) (localRule b c d) (localRule c d e))
    (localRule (localRule b c d) (localRule c d e) (localRule d e f))
    (localRule (localRule c d e) (localRule d e f) (localRule e f g))

private theorem sites (x : Row) (i : Int) :
    Loop.turn x i=three (x (i-4)) (x (i-3)) (x (i-2)) (x (i-1))
      (x i) (x (i+1)) (x (i+2)) := by
  simp only [Loop.turn,run,step,three]
  congr 4 <;> omega

theorem prepare (g : Contact x true) : Gate (Loop.turn x) true := by
  have h (i : Int) (l : i<0) : x i=Pulse.base 0 i := by
    rcases show i< -2 ∨ i= -2 ∨ i= -1 by omega with p|p|p
    · exact g.left i p
    · subst i;exact g.value
    subst i;exact g.wall
  have a (i : Int) (l : i< -2) : Loop.turn x i=Pulse.base 0 i := by
    have e : Loop.turn x i=Loop.turn (Pulse.base 0) i := by
      rw [sites,sites,h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),
        h _ (by omega),h _ (by omega),h _ (by omega)]
    rw [e,Loop.turn,Pulse.travel,Pulse.base,Pulse.base]
    apply decide_eq_decide.mpr
    omega
  have q : Loop.turn x (-2)=true ∧ Loop.turn x (-1)=true ∧ Loop.turn x 0=true ∧
      Loop.turn x 1=false ∧ Loop.turn x 2=false := by
    have e (a b c d f : Bool) (r : (a=true ∧ b=false ∧ c=false) ∨ (a=false ∧ b=true)) :
        three true true false false true true a=true ∧
        three true false false true true a b=true ∧
        three false false true true a b c=true ∧
        three false true true a b c d=false ∧
        three true true a b c d f=false := by
      decide +revert +kernel
    have u := e _ _ _ (x 3) (x 4) g.rail
    simp (disch:=decide) only [sites,h]
    exact u
  exact ⟨⟨a,q.1,q.2.1,Or.inl q.2.2⟩,q.2.2.1,q.2.2.2.1⟩

theorem marker (g : Contact x false) : Loop.Prefix x := by
  intro i l
  rw [Loop.marker]
  by_cases h : i= -1
  · subst i;exact g.wall
  rw [if_neg h]
  by_cases e : i= -2
  · subst i;exact g.value
  rw [if_neg e,g.left _ (by omega),Loop.bg,Pulse.base]
  apply decide_eq_decide.mpr
  omega

theorem prepareLow (g : Contact x false) : Gate (Loop.frame x 2) false := by
  have p := (Loop.cycle (marker g) 0).1
  have h : Loop.choose x=false := by
    rcases g.rail with ⟨_,a,b⟩|⟨a,b⟩
    · rw [Loop.choose,a];exact b
    rw [Loop.choose,b];exact a
  rw [h] at p
  have a (i : Int) (l : i< -2) : Loop.frame x 2 i=Pulse.base 0 i := by
    rw [p.left i (by omega),Loop.marker,if_neg (by omega),if_neg (by omega),Loop.bg,Pulse.base]
    apply decide_eq_decide.mpr
    omega
  exact ⟨⟨a,p.left (-2) (by decide),p.left (-1) (by decide),Or.inr ⟨p.bit,p.guard⟩⟩,
    p.bit,p.guard⟩

theorem regenerate (g : Contact x v) : Gate (Loop.frame x 2) v := by
  cases v
  · exact prepareLow g
  have h : Loop.frame x 0=x := by funext i;simp [Loop.frame,run]
  rw [show 2=0+1+1 from rfl,Loop.frame_succ,Loop.frame_succ,h]
  exact prepare (prepare g).toContact

def At (x : Row) (j : Int) (v : Bool) := Gate (Pulse.atSite x j) v
def Port (x : Row) (j : Int) (v : Bool) := Contact (Pulse.atSite x j) v

theorem advance {j : Int} (g : Port x j v) :
    At (run x 6) (j-2) v := by
  have h := regenerate g
  have e : Loop.frame (Pulse.atSite x j) 2=Pulse.atSite (run x 6) (j-2) := by
    funext i
    rw [Loop.frame,Pulse.translated,Pulse.atSite,show j+(i-↑(2:Nat))=j-2+i by omega]
  rw [e] at h
  exact h

theorem repeatGate {j : Int} (g : Port x j v) (n : Nat) (l : 0<n) :
    At (run x (6*n)) (j-2*n) v := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : n=0
    · subst n;simpa using advance g
    rw [Nat.mul_succ,run_add,show j-2*↑(n+1:Nat)=j-2*n-2 by omega]
    exact advance (ih (by omega)).toContact

theorem switched {j : Int} (g : Port x j v) (a : Bool) :
    Port (setAt x (j-2) a) j a := by
  have e : Pulse.atSite (setAt x (j-2) a) j=setAt (Pulse.atSite x j) (-2) a := by
    funext i
    simp only [Pulse.atSite,setAt,show (j+i=j-2) ↔ i= -2 by omega]
  rw [Port,e]
  exact load g a

end Rule30.TrackSpool.Front
