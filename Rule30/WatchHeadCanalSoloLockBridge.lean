import Rule30.WatchHeadCanalSoloLockMargin

/-! Only a finite bridge is required while its western neighbor
keeps the expected rhythm. The east and the far west are unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 5500

structure Bridge (x : Row) (s j : Int) : Prop where
  width : s≤j-36
  west : ∀i, s≤i → i<j-32 → x i=Steer.wall (j+116) i
  pad : Has x (j-32) 32 Gate.pad
  high : x j=true

def clocked (x : Row) (s j : Int) (t : Nat) :=
  ∀r<t, run x r (s-1)=Steer.wall (referenceAt j r) (s-1)

def complete (x : Row) (s j : Int) : Row := fun i =>
  if i<s then Steer.wall (j+116) i else x i

variable {x : Row} {s j : Int} {t : Nat}

theorem Bridge.prepared (h : Bridge x s j) : Gate.Ready (complete x s j) j true := by
  have p := h.width
  refine ⟨?_,?_,?_⟩
  · intro i l
    unfold complete;split
    · rfl
    exact h.west _ (by omega) l
  · intro i u
    rw [complete,if_neg (by omega)]
    exact h.pad _ u
  rw [complete,if_neg (by omega),h.high]

theorem Bridge.equal (h : Bridge x s j) (g : clocked x s j t) :
    ∀i≥s, run x t i=run (complete x s j) t i := by
  induction t with
  | zero =>
    intro i a
    rw [run,run,complete,if_neg (by omega)]
  | succ t ih =>
    have f : ∀i≥s-1,run x t i=run (complete x s j) t i := by
      intro i l
      by_cases z : i=s-1
      · rw [z,g t (Nat.lt_succ_self _),lower h.prepared _ _ (by have := h.width;omega)]
      exact ih (fun r e => g r (by omega)) _ (by omega)
    intro i a
    rw [run,run,Rule30.step,Rule30.step,f _ (by omega),f _ (by omega),f _ (by omega)]

theorem Bridge.first (h : Bridge x s j) (g : clocked x s j t) :
    (∀i,s≤i → i<location j t → run x t i=Steer.wall (referenceAt j t) i) ∧
    run x t (location j t)≠Steer.wall (referenceAt j t) (location j t) := by
  have z := earliest h.prepared t
  have l : s≤location j t := by have := margin j t;have := h.width;omega
  refine ⟨fun i a b => (h.equal g i a).trans (z.west i b),?_⟩
  rw [h.equal g _ l]
  exact z.start

theorem Bridge.shield (h : Bridge x s j) (g : clocked x s j t) :
    run x t s=Steer.wall (referenceAt j t) s :=
  (h.first g).1 _ (Int.le_refl _) (by have := margin j t;have := h.width;omega)

theorem Bridge.closest (h : Bridge x s j) (g : clocked x s j 11) :
    run x 11 (j-35)≠Steer.wall (referenceAt j 11) (j-35) := by
  have z := (h.first g).2
  rw [sharp] at z
  exact z

theorem Bridge.excludes (h : Bridge x s j) (g : clocked x s j t)
    (i : Int) (hi : s≤i)
    (a : ∀k,s≤k → k<i → run x t k=Steer.wall (referenceAt j t) k)
    (b : run x t i≠Steer.wall (referenceAt j t) i) :
    (i-referenceAt j t)%137≠71 ∧ (0<t → (i-referenceAt j t)%137≠126) := by
  have z := earliest h.prepared t
  have v : i=location j t := by
    rcases Int.lt_trichotomy i (location j t) with l|l|l
    · exact False.elim (b ((h.first g).1 _ hi l))
    · exact l
    have p : s≤location j t := by have := margin j t;have := h.width;omega
    exact False.elim ((h.first g).2 (a _ p l))
  rw [v]
  have e := Lock.excludes h.prepared t
  exact ⟨fun f => e.1 ⟨_,_,z,f⟩,fun l f => e.2 l ⟨_,_,z,f⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
