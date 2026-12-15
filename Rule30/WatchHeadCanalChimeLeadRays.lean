import Rule30.WatchHeadCanalChimeLeadPath

/-! The six visible taps are fixed throughout a given installation.
At the writer the field delay is zero on both branches. At the
completed positive append the unique delay is 1066 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Fast (Clock)
open Watched.Control.Motion.Vault (Ray.walk)

def point (a : Bool) : Nat → Nat
  | 0 => 33
  | 1 => 32
  | 2 => 30
  | 3 => 29
  | 4 => 27
  | _ => if a then 24 else 20

theorem actual (n : Nat) (a : Bool) (i : Nat) (l : i<6) :
    (sender n a).tap i=site n+1+↑(point a i) := by
  have g : ∀j : Fin 6,Ray.walk (seed a>>>point a j.val) (2*2^j.val)=
      (seed a>>>point a j.val) ^^^ 1 := by cases a <;> decide +kernel
  exact atTap n a _ _ (g ⟨i,l⟩)

theorem localBit (n : Nat) (a : Bool) (i : Nat) (l : i<6) (u : Nat) :
    (sender n a).row u ((sender n a).tap i)=
      (Ray.walk (seed a) (2*u)).testBit (point a i) := by
  rw [actual _ _ i l]
  exact (topField n a).run (2*u) _

variable (xs : List Letter) (a : Bool)

def baseCount := 64*(16*completed xs+7)

theorem follow (u : Nat) (i : Int) :
    (fast xs a).row (baseCount xs+u) i=
      (sender (depth (stage xs)) a).row u (i+↑(stage xs)) := by
  simp only [Clock.row,fast,sender]
  rw [Nat.mul_add,show 2*baseCount xs=stage xs by unfold baseCount stage;omega,
    translated,arrived]

theorem locations (i : Nat) :
    (fast xs a).tap i+↑(stage xs)=(sender (depth (stage xs)) a).tap i := by
  let q := fast xs a
  let r := sender (depth (stage xs)) a
  have h := q.front (baseCount xs) i
  have g := r.front 0 i
  rw [Nat.zero_add] at g
  have e (j : Int) : q.row (baseCount xs) j=r.row 0 (j+↑(stage xs)) := follow xs a 0 j
  rcases Int.lt_trichotomy (q.tap i+↑(stage xs)) (r.tap i) with l|l|l
  · have u := h.2 (r.tap i-↑(stage xs)) (by omega)
    rw [e,follow,Int.sub_add_cancel] at u
    exact False.elim (g.1 u)
  · exact l
  have u := g.2 _ l
  exact False.elim (h.1 ((follow xs a _ _).trans (u.trans (e _).symm)))

theorem read (u : Nat) (i : Nat) (h : i<6) :
    (fast xs a).row (baseCount xs+u) ((fast xs a).tap i)=
      (Ray.walk (seed a) (2*u)).testBit (point a i) := by
  rw [follow,locations,localBit _ _ i h]

theorem phase (j u k : Nat) (p : 13*j+2^6*k=baseCount xs+u) (i : Nat) (h : i<6) :
    (fast xs a).row (13*j) ((fast xs a).tap i)=
      (Ray.walk (seed a) (2*u)).testBit (point a i) := by
  rw [←(fast xs a).periodic (13*j) 6 k _ ((fast xs a).decreasing h),p,read _ _ _ _ h]

theorem atWriter : Display.index (fast xs a) [a]=0 := by
  apply Display.unique _ _ (by decide : 0<2^6)
  intro i l
  rw [phase xs a 0 0 (16*completed xs+7) (by unfold baseCount;omega) i l]
  have h : ∀j : Fin 6,(Ray.walk (seed a) (2*0)).testBit (point a j.val)=
      Display.data [a] j.val := by cases a <;> decide +kernel
  exact h ⟨i,l⟩

theorem atFlag : Display.index (fast xs true) flag=41 := by
  apply Display.unique _ _ (by decide : 41<2^6)
  intro i l
  rw [phase xs true 41 85 (16*completed xs) (by unfold baseCount;omega) i l]
  have h : ∀j : Fin 6,(Ray.walk (seed true) (2*85)).testBit (point true j.val)=
      Display.data flag j.val := by decide +kernel
  exact h ⟨i,l⟩

theorem writerTime : visible xs a (count xs)=2048*rank xs := by
  rw [visible,startRank,singleton]
  change Display.date _ _ [a]=_
  rw [Display.date,Display.shift,atWriter,Nat.mul_zero,Nat.add_zero]

theorem displayTime :
    visible xs true (count xs+1)=stage xs+170 := by
  rw [visible,(generated xs).1,(generated xs).2,Display.date,Display.shift,atFlag]
  unfold stage
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
