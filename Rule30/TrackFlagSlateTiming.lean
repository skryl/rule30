import Rule30.TrackFlagSlateReceiver

/-! Every ordinary tick of the sensor stream is consumed. The
cursor is a proof device for matching the state to the abstract
sequence of epochs. It is never read by the receiver. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Glide (P Starts)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

def cursor (p : CTS.Program) (t : Nat) :=
  let e := epoch p t
  if finish p e+2<t then e+1 else e

theorem beforeRead (p : CTS.Program) (t : Nat) (g : t=finish p (epoch p t)+2) :
    cursor p t=epoch p t := by
  simp only [cursor,if_neg (by omega : ¬finish p (epoch p t)+2<t)]

theorem cursorNext (p : CTS.Program) (t : Nat) :
    cursor p (t+1)=if t=finish p (epoch p t)+2 then epoch p t+1 else cursor p t := by
  let e := epoch p t
  let d := epoch p (t+1)
  have a := (within p e t).mp rfl
  have b := (within p d (t+1)).mp rfl
  have u : e≤d := by
    by_cases y : d<e
    · have x := (reaches p d t).mpr y
      omega
    omega
  by_cases h : d=e
  · change epoch p (t+1)=epoch p t at h
    simp only [cursor,h]
    repeat' split
    all_goals omega
  have g := (reaches p e (t+1)).mpr (show e<d by omega)
  have m : d=e+1 := (within p _ _).mpr ⟨.inr (by omega),by
    have f := growth p (e+1)
    omega⟩
  have y := window p e
  have z := window p (e+1)
  have j : date p (e+1)≤finish p (e+1) := Nat.le_add_right ..
  change (if finish p d+2<t+1 then d+1 else d)=
    if t=finish p e+2 then e+1 else if finish p e+2<t then e+1 else e
  rw [m,if_neg (by omega),if_neg (by omega),if_pos (by omega)]

variable {p : CTS.Program}

theorem stored (a : Starts p) (w : Word) (t : Nat) :
    (state p (view p ((Queue.code p).row w)) t).pipe=Slate.memory p (P p) w (cursor p t) := by
  induction t with
  | zero =>
    have u : epoch p 0=0 := by simp [epoch,Nat.log2_zero]
    have y : cursor p 0=0 := by simp [cursor,u]
    rw [y]
    rfl
  | succ t ih =>
    have d := congrArg Prod.fst (localStep a w t)
    dsimp only at d
    rw [cursorNext]
    rw [ih] at d
    by_cases g : t=finish p (epoch p t)+2
    · rw [if_pos g,beforeRead p t g] at d
      rw [if_pos g,Slate.memory]
      exact d
    rw [if_neg g] at d ⊢
    exact d

theorem atTick (a : Starts p) (w : Word) (t : Nat) :
    hit p (input (P p) ((Queue.code p).row w)) t=true ↔
      ∃e,t=finish p e+2 ∧ Slate.alarm p (P p) w e=true := by
  have q : input (P p)=view p := rfl
  rw [q]
  have d := congrArg Prod.snd (localStep a w t)
  dsimp only at d
  rw [stored a w] at d
  by_cases g : t=finish p (epoch p t)+2
  · rw [if_pos g,beforeRead p t g] at d
    rw [d]
    constructor
    · exact fun h => ⟨_,g,h⟩
    rintro ⟨e,rfl,f⟩
    rw [appointed]
    exact f
  rw [if_neg g] at d
  rw [d]
  constructor
  · intro h;contradiction
  rintro ⟨e,rfl,_⟩
  exact False.elim (g (by rw [appointed]))

end Rule30.TrackFlag.Walk.Feed
