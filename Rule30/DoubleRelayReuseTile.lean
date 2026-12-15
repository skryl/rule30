import Rule30.DoubleRelayReuseHistory

/-! Return the second sign to a guarded interface, preserving the
entire lower operand tape. Each intervening signal is independently
replaceable. -/
namespace Rule30.Two.Feedback.Five.OutPort.Reuse
open Ruler Routing.Op

variable {x y : Row} {b s : Bool}

theorem deliver (a : LeftEq x (shieldAgain y)) (k : Fringe x s) :
    LeftEq (frame x 2) y ∧ frame x 2 0=(!s) ∧ frame x 2 1=true := by
  obtain ⟨f,g,h,i,j,l⟩ := k
  have a0 : Packet.Has x 0 2 1 := by
    intro n hn
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · exact f.symm
    exact g.symm
  have a1 : Packet.Has (frame x 1) 0 2 1 := by
    intro n hn
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · change true=localRule (x 0) (x 1) (x 2)
      rw [f,g,h];rfl
    change false=localRule (x 1) (x 2) (x 3)
    rw [g,h,i];rfl
  refine ⟨?_,?_⟩
  · rw [show 2=1+1 from rfl,Ruler.add]
    exact rewound (rewound a a0) a1
  change localRule (localRule (x 0) (x 1) (x 2)) (localRule (x 1) (x 2) (x 3))
      (localRule (x 2) (x 3) (x 4))=(!s) ∧
    localRule (localRule (x 1) (x 2) (x 3)) (localRule (x 2) (x 3) (x 4))
      (localRule (x 3) (x 4) (x 5))=true
  rw [f,g,h,i,j,l];cases s <;> decide

theorem choose (a : LeftEq x (shieldAgain y)) (k : Fringe x s) (v : Bool) :
    let z := frame (put x 4 v) 2
    LeftEq z y ∧ z 0=(!v) ∧ z 1=true := by
  have f : LeftEq (put x 4 v) (shieldAgain y) := by
    intro i hi
    rw [put,if_neg (by omega),a _ hi]
  exact deliver f ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1,rfl,k.2.2.2.2.2⟩

/-- After replacing the eastern written sign and its emission, the new
western sign may itself be replaced without disturbing the lower tape. -/
theorem steer (a : LeftEq x (install b y)) (g : x 1=true) (e p v : Bool) :
    let z := outcome b x e p
    let r := frame (put z 4 v) 2
    digit z=minus (stored b) p ∧ z 4=sign (stored b) p ∧
    LeftEq r y ∧ r 0=(!v) ∧ r 1=true := by
  obtain ⟨l,d,k⟩ := late a g e p
  exact ⟨d,k.2.2.2.2.1,choose l k v⟩

theorem useSign (a : LeftEq x (install b y)) (g : x 1=true) (e p : Bool) :
    let z := outcome b x e p
    let r := frame z 2
    digit z=minus (stored b) p ∧ z 4=sign (stored b) p ∧
    LeftEq r y ∧ r 0=(!sign (stored b) p) ∧ r 1=true := by
  obtain ⟨l,d,k⟩ := late a g e p
  exact ⟨d,k.2.2.2.2.1,deliver l k⟩

theorem alignment (x : Row) (t : Nat) : Guarded.after x t 68=frame (view x) t :=
  (Rotor.Front.move x (-68) t).symm

theorem actual (a : LeftEq x (install b y)) (g : x 1=true) :
    outcome b x (!(x 0)) (!(x 0))=frame (view x) 40 := by
  unfold install at a
  rw [outcome,before,stored,natural a g,←Ruler.add]

theorem action (b c : Bool) : (!sign (stored b) (!c))=(b ^^ c) := by
  cases b <;> cases c <;> rfl

structure Seen (b : Bool) (x : Row) : Prop where
  input : Loaded (view x) (odd b) true (x 0)
  written : digit (frame (view x) 11)=(stored b).val
  eastWritten : east (frame (view x) 11)=2-(x 0).toNat
  emit : frame (view x) 13 46=(!x 0)
  rewritten : digit (frame (view x) 40)=minus (stored b) (!x 0)
  high : frame (view x) 40 4=sign (stored b) (!x 0)
  output : frame (view x) 42 0=(!frame (view x) 40 4)

theorem send (a : LeftEq x (install b y)) (g : x 1=true) :
    let r := Guarded.after x 42 68
    Seen b x ∧ LeftEq r y ∧ r 0=(b ^^ x 0) ∧ r 1=true := by
  have u := useSign a g (!(x 0)) (!(x 0))
  dsimp only at u
  rw [actual a g,←Ruler.add] at u
  obtain ⟨d,f,l,e,p⟩ := u
  unfold install at a
  have v := linked a g
  have t := v.twice
  dsimp only
  rw [alignment]
  refine ⟨⟨v,t.2.1,t.2.2.2.1,t.2.2.2.2.2.2.1,d,f,?_⟩,l,e.trans (action _ _),p⟩
  rw [f];exact e

def tile (b : Bool) : Guarded.Tile where
  ticks := 42
  cells := 68
  pos := by decide
  act c := b ^^ c
  make := install b
  Observed := Seen b
  preserve := installPins b
  send := send

end Rule30.Two.Feedback.Five.OutPort.Reuse
