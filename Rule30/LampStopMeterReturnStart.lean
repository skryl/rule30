import Rule30.LampStopMeterReturnClock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 16000000

/-!
All observation windows are covered, including those that start before
the selected visit and end after it. Both the ordinary orbit and the
single-bit intervention agree on this initial stretch of the clock.
-/
namespace Field.Machine.Finite.Beacon.Landing
open Grid.Revisit.Visit.Dispatch.Return (Trigger)

def Covers (x : Row) (u : Nat) :=
  ∀j : Int,-7≤j → j≤23*↑u+7 → run x u j=wallpaper j

variable {x z : Row} {u t r : Nat} {d phase accept : Bool} {y : Nat → Bool}

theorem covered (h : ∀j : Int,j≤↑(east r) → run x u j=target r accept j)
    (l : 2*u≤r) : Covers x u := by
  intro j a b
  rw [h _ (by unfold east;omega),target,Cap.close,if_neg (by unfold date due;omega),
    clock _ _ _ (by omega)]

theorem earlier (p : Covers x u) (l : t≤u+7) :
    run x t 0=beat 0 (29*u+t) := by
  have f : run x t 0=run wallpaper (29*u+t) 0 := by
    by_cases e : t≤u
    · exact reverse e (by decide) (by omega) (fun j a b => p _ (by omega) (by omega))
    obtain ⟨q,h⟩ := Nat.exists_eq_add_of_le (by omega : u≤t)
    rw [h,run_add,←Nat.add_assoc,run_add wallpaper]
    apply light_cone
    intro j a b
    rw [p _ (by omega) (by omega),passive,periodic,show (29*u+u)%30=0 by omega,
      ←periodic (t:=0)]
    rfl
  rw [f,passive]
  rfl

theorem hearing (p : Covers x u) (q : ∀v≤u+7,y v=run x v 0)
    (g : ∀v,y (u+v)=run z v 0) : Cap.hit y ↔ Cap.rings z := by
  constructor
  · rintro ⟨s,h⟩
    by_cases e : s<u
    · have b : ∀j : Fin 30,¬∀i : Fin 8,beat 0 (j.val+i.val)=(codeword true).testBit i.val :=
        by decide +kernel
      apply False.elim
      apply b ⟨(29*u+s)%30,by omega⟩
      intro i
      have d := h i
      rw [q _ (by omega),earlier p (by omega)] at d
      rw [←d,beat,beat]
      exact congrArg (pattern 0).testBit (by dsimp only;omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    refine ⟨v,?_⟩
    intro i
    rw [←g,←Nat.add_assoc]
    exact h i
  rintro ⟨v,h⟩
  refine ⟨u+v,?_⟩
  intro i
  rw [Nat.add_assoc,g]
  exact h i

theorem detect (p : ∀j : Int,j≤↑(east r) → run x u j=target r accept j) (l : 2*u≤r)
    (h : Trigger (run x u) (east r) phase d) :
    Cap.rings x ↔ d=accept := by
  have f := hearing (y:=fun t => run x t 0) (z:=run x u) (covered p l) (fun _ _ => rfl)
    (fun v => congrFun (run_add x u v) 0)
  exact f.trans (receive h p)

theorem change {J : Int} {b : Bool}
    (p : ∀j : Int,j≤↑(east r) → run x (t+4) j=target r accept j) (l : 2*(t+4)≤r)
    (e : 11<J) (a : ∀j : Int,j≤↑(east r) → run (Dispatch.set (run x t) J b) 4 j=target r accept j)
    (h : Trigger (run (Dispatch.set (run x t) J b) 4) (east r) phase d) :
    Cap.hit (Dispatch.diagnostic x t J b) ↔ d=accept := by
  apply Iff.trans _ (receive h a)
  apply hearing (covered p l)
  · intro v k
    rw [Dispatch.diagnostic]
    split
    · rfl
    rename_i g
    have u : run (Dispatch.set (run x t) J b) (v-t) 0=run (run x t) (v-t) 0 := by
      apply light_cone
      intro j _ a
      rw [Dispatch.set,if_neg (by omega)]
    rw [u,←run_add,show t+(v-t)=v by omega]
  intro v
  rw [Dispatch.diagnostic,if_neg (by omega),←run_add,show t+4+v-t=4+v by omega]

end Field.Machine.Finite.Beacon.Landing
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
