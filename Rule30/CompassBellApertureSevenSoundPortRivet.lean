import Rule30.WatchHeadCanalEarlier
import Rule30.CompassBellApertureSevenSoundPortLive

/-! A two-input comparator with an eleven-cell return invariant.
To install the west side, specify the desired middle bit and the
expected right input of the local rule on each tick. Inversion
fills all western columns. A disagreement can change the physical
middle bit one tick later. The orbit itself is ordinary Rule 30. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

abbrev Feed := Nat → Bool × Bool

def side (w : Feed) : Nat → Feed
  | 0 => w
  | i+1 => fun t => Watched.Control.push ((side w i (t+1)).1) (side w i t)

def west (w : Feed) (t : Nat) : Row := fun i => (side w (-i).toNat t).1

def Aligned (x : Row) (w : Feed) (t : Nat) := ∀i : Nat, x (-↑i)=(side w i t).1

variable {x : Row} {w v : Feed} {t n : Nat}

theorem initial (w : Feed) (t : Nat) : Aligned (west w t) w t := by
  intro i
  simp [west]

theorem mirror (g : ∀j, t≤j → j≤t+n → w j=v j) : side w n t=side v n t := by
  induction n generalizing t with
  | zero => exact g t (by omega) (by omega)
  | succ n ih =>
    dsimp only [side]
    rw [ih (t:=t+1) (fun i l h=>g i (by omega) (by omega)),
      ih (t:=t) (fun i l h=>g i l (by omega))]

theorem transfer {u : Nat} (g : ∀ j, w (t+j)=v (u+j)) (i : Nat) :
    side w i t=side v i u := by
  induction i generalizing t u with
  | zero => exact g 0
  | succ i ih =>
    have l (j : Nat) : w (t+1+j)=v (u+1+j) := by
      rw [Nat.add_assoc,Nat.add_assoc,g]
    dsimp only [side]
    rw [ih l,ih g]

theorem Aligned.change {u : Nat} (h : Aligned x w t)
    (g : ∀j, w (t+j)=v (u+j)) : Aligned x v u :=
  fun i=>(h i).trans (congrArg Prod.fst (transfer g i))

theorem Aligned.mid (h : Aligned x w t) : x 0=(w t).1 := by
  simpa using h 0

theorem Aligned.pin (h : Aligned x w t) :
    x (-1)=localRule (w (t+1)).1 (w t).1 (w t).2 := h 1

theorem Aligned.left (h : Aligned x w t) (i : Nat) :
    Rule30.step x (-↑(i+1:Nat))=(side w (i+1) (t+1)).1 := by
  rw [Rule30.step,show -↑(i+1:Nat)-1= -↑(i+2:Nat) by omega,
    show -↑(i+1:Nat)+1= -↑i by omega,h,h,h]
  change localRule
      (localRule (side w (i+1) (t+1)).1 (side w (i+1) t).1 (side w i t).1)
      (side w (i+1) t).1 (side w i t).1=(side w (i+1) (t+1)).1
  exact (show ∀a b c,localRule (localRule a b c) b c=a by decide) _ _ _

theorem Aligned.step (h : Aligned x w t)
    (f : (x 0 || x 1)=((w t).1 || (w t).2)) : Aligned (Rule30.step x) w (t+1) := by
  intro i
  cases i with
  | zero =>
    change localRule (x (-1)) (x 0) (x 1)=(w (t+1)).1
    simp only [h.pin,localRule,f,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  | succ i => exact h.left i

theorem agree (w : Feed) (t : Nat) (i : Int) (h : i<0) :
    Rule30.step (west w t) i=west w (t+1) i := by
  obtain ⟨j,rfl⟩ : ∃j:Nat, i= -↑(j+1:Nat) := ⟨(-i-1).toNat,by omega⟩
  exact ((initial w t).left j).trans ((initial w (t+1)) (j+1)).symm

theorem backward {b : Int} (l : b<0) (h : Lower (west w t) b 8) :
    Lower (west w 0) (b-41*↑t) 8 := by
  induction t generalizing b with
  | zero => simpa using h
  | succ t ih =>
    have e : Lower (Rule30.step (west w t)) b 8 := by
      intro i
      rw [agree _ _ _ (by omega),h]
    rw [show b-41*↑(t+1:Nat)=b-41-41*↑t by omega]
    exact ih (by omega) (Latch.prior e)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
