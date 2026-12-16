import Rule30.DoubleRelayBobbinTrackLatchDuoEastBlank

/-! A two-column test to the west of the moving sender.
A zero strip of width at least two is equivalent to a blank initial
backward cone. In particular no western continuation can hide a
nonzero cell in that cone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def zeros (x : Row) (t : Nat) (a b : Int) :=
  ∀ y : Int, a ≤ y → y ≤ b → run x t y=false

def silent (x : Row) (t : Nat) (a b : Int) (d : Nat) :=
  ∀j, j≤d → zeros x (t+j) a b

variable {x : Row} {t : Nat} {a b : Int}

theorem widen (u : a<b) :
    zeros x t a b ∧ zeros x (t+1) a b ↔ zeros x t (a-1) (b+1) := by
  constructor
  · rintro ⟨f,g⟩ y l r
    rcases (show y=a-1 ∨ y=b+1 ∨ (a≤y ∧ y≤b) by omega) with rfl | rfl | z
    · have h := g a (by omega) (by omega)
      rw [run,Rule30.step,f a (by omega) (by omega),f (a+1) (by omega) (by omega)] at h
      simpa [localRule] using h
    · have h := g b (by omega) (by omega)
      rw [run,Rule30.step,f _ (by omega) (by omega),f _ (by omega) (by omega)] at h
      simpa [localRule] using h
    exact f y z.1 z.2
  intro h
  refine ⟨fun y l r => h y (by omega) (by omega),?_⟩
  intro y l r
  rw [run,Rule30.step,h _ (by omega) (by omega),h _ (by omega) (by omega),
    h _ (by omega) (by omega)]
  rfl

theorem cone (u : a<b) (d : Nat) :
    silent x t a b d ↔ zeros x t (a-↑d) (b+↑d) := by
  induction d generalizing a b with
  | zero => simp [silent]
  | succ d ih =>
    rw [Int.natCast_succ,show a-(↑d+1)=a-1-↑d by omega,
      show b+(↑d+1)=b+1+↑d by omega,←ih (by omega)]
    constructor
    · exact fun g j l => (widen u).mp ⟨g j (by omega),g (j+1) (by omega)⟩
    intro g j l
    cases j with
    | zero => exact ((widen u).mpr (g 0 (by omega))).1
    | succ j => exact ((widen u).mpr (g j (by omega))).2

def hit (x : Row) (t : Nat) (a : Int) (d : Nat) :=
  ∃j, j≤d ∧ (run x (t+j) (a-↑d-1)=true ∨ run x (t+j) (a-↑d)=true)

theorem silence (x : Row) (t : Nat) (a : Int) (d : Nat) :
    ¬hit x t a d ↔ zeros x t (a-↑(2*d+1:Nat)) a := by
  rw [show a-↑(2*d+1:Nat)=a-↑d-1-↑d by omega]
  have p := cone (x:=x) (t:=t) (a:=a-↑d-1) (b:=a-↑d) (by omega) d
  rw [Int.sub_add_cancel] at p
  rw [←p]
  constructor
  · intro h j l y e f
    apply Bool.eq_false_iff.mpr
    intro k
    rcases (show y=a-↑d-1 ∨ y=a-↑d by omega) with rfl | rfl
    · exact h ⟨j,l,Or.inl k⟩
    exact h ⟨j,l,Or.inr k⟩
  rintro h ⟨j,l,e|e⟩
  · exact Bool.false_ne_true ((h j l _ (by omega) (by omega)).symm.trans e)
  exact Bool.false_ne_true ((h j l _ (by omega) (by omega)).symm.trans e)

variable {P v : Word} {H : Prop} {i d w : Nat}

def heard (P v : Word) (i w n d : Nat) :=
  hit (row P v) (instant P v i w n) (point P v i w n) d

theorem exact (h : Emitter P v H) (i n : Nat) (l : 2*d+1≤w) :
    heard P v i w n d ↔ samples P v true i=true := by
  rw [heard]
  cases e : samples P v true i with
  | false =>
    have z : ¬hit (row P v) (instant P v i w n) (point P v i w n) d := by
      apply (silence ..).mpr
      exact fun y l' r => clear h e w n (by omega) (by omega)
    simp [z]
  | true =>
    refine iff_of_true ?_ rfl
    apply Classical.byContradiction
    intro k
    have z := (silence ..).mp k
    have s := z (point P v i w n) (by omega) (by omega)
    rw [point,instant,copy,e] at s
    contradiction

/-- For a silent cone a single change of the transmitted site
creates a first return at exactly the final tick on the eastern
member of the pair. -/
theorem strike (d : Nat) (quiet : zeros x t (a-↑(2*d+1:Nat)) a) :
    let y := Quiet.Beam.veto x t a
    (∀j, j<d → run y j (a-↑d-1)=false ∧ run y j (a-↑d)=false) ∧
    run y d (a-↑d-1)=false ∧ run y d (a-↑d)=true := by
  let y := Quiet.Beam.veto x t a
  have z : ∀j, j≤d → run y j (a-↑j)=true ∧ zeros y j (a-↑(2*d+1:Nat)+↑j) (a-↑j-1) := by
    intro j
    induction j with
    | zero =>
      intro l
      constructor
      · simp [y,Quiet.Beam.veto,quiet a (by omega) (by omega),run]
      intro i m n
      simp only [y,Quiet.Beam.veto,run,if_neg (show i≠a by omega)]
      exact quiet i (by omega) (by omega)
    | succ j ih =>
      intro l
      obtain ⟨u,p⟩ := ih (by omega)
      refine ⟨?_,?_⟩
      · rw [run,Rule30.step,p _ (by omega) (by omega),p _ (by omega) (by omega),
          show a-↑(j+1:Nat)+1=a-↑j by omega,u]
        rfl
      intro i m n
      rw [run,Rule30.step,p _ (by omega) (by omega),p _ (by omega) (by omega),
        p _ (by omega) (by omega)]
      rfl
  refine ⟨fun j l => ?_,(z d (by omega)).2 _ (by omega) (by omega),(z d (by omega)).1⟩
  have m := (z j (by omega)).2
  exact ⟨m _ (by omega) (by omega),m _ (by omega) (by omega)⟩

theorem struck (h : Emitter P v H) (b : samples P v true i=false)
    (n : Nat) (l : 2*d+1≤w) :
    let a := point P v i w n
    let y := Quiet.Beam.veto (row P v) (instant P v i w n) a
    (∀j, j<d → run y j (a-↑d-1)=false ∧ run y j (a-↑d)=false) ∧
    run y d (a-↑d-1)=false ∧ run y d (a-↑d)=true :=
  strike d (fun y m r => clear h b w n (by omega) (by omega))

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
