import Rule30.TrackFlagDuoSmallState

/-! No tag can keep the reader busy at an opening. An earlier
tag would have to survive an entire coast. The reader therefore
cannot miss a genuine winning trial by ignoring overlapping tags. -/
namespace Rule30.TrackFlag.Walk.Duo.Small
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Glide (Starts)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {p : CTS.Program} {w : Word} {e j k t : Nat} {f : Nat → Sight}

theorem gone (z : tag (view p ((Queue.code p).row w)) j=true) (l : j<date p e-3)
    (b : ∀u,j+3≤u → u<date p e-3-1 → view p ((Queue.code p).row w) u=blank) :
    False := by
  let d := epoch p j
  have f : date p d≤finish p d := Nat.le_add_right ..
  obtain ⟨a,v⟩ := sound z
  have g := stationary a v (show epoch p j=d from rfl)
  have q : j+3≤finish p d+11 ∧ date p d≤j+3 := by rcases g with h|h <;> omega
  have y := expires q.1 b
  have m := sameEpoch (p:=p) (e:=d) (t:=date p e-3) (by omega) (by omega)
  have u : date p e≤finish p e := Nat.le_add_right ..
  have n := inside (p:=p) (e:=e) (t:=date p e-3) (by omega) (by omega)
  have r : e=d := n.symm.trans m
  rw [r] at l
  omega

theorem ready (p : CTS.Program) (w : Word) (e : Nat) :
    let f := view p ((Queue.code p).row w)
    state f (date p e-3)=.idle (some (f (date p e-3-1))) := by
  let f := view p ((Queue.code p).row w)
  have a := age p e
  have h := stored f (date p e-3)
  dsimp only
  change state f _ = _
  cases g : state f (date p e-3) with
  | idle b =>
    rw [g] at h
    cases b with
    | none => rw [saved] at h;omega
    | some b => rw [saved] at h;rw [h.2]
  | flight i =>
    rw [g,saved] at h
    obtain ⟨j,z,v,_,b⟩ := h
    exact False.elim (gone z v fun u r d => b _ r (by omega))
  | pending =>
    rw [g,saved] at h
    obtain ⟨j,z,v,b,_⟩ := h
    exact False.elim (gone (e:=e) z (by omega) b)

theorem launch (a : 0<k) (q : state f k=.idle (some (f (k-1))))
    (z : tag f k=true) : state f (k+1)=.flight 0 := by
  rw [tagNext a] at z
  rw [state,q,next,if_pos z]

def stage (k t : Nat) : Fin 8 := ⟨min 7 (t-k-1),by omega⟩

theorem fly (q : state f (k+1)=.flight 0) (l : k+1≤t)
    (b : ∀u,k+3≤u → u<t → f u=blank) : state f t=.flight (stage k t) := by
  induction l with
  | refl =>
    rw [q]
    congr 1
    apply Fin.ext
    simp only [stage,Fin.val_zero]
    omega
  | @step t l ih =>
    have a := ih (fun u h r => b _ h (by omega))
    have v : (stage k t).val<2 ∨ f t=blank := by
      by_cases h : k+3≤t
      · exact .inr (b _ h (by omega))
      left
      simp only [stage]
      omega
    rw [state,a,next,if_pos v]
    congr 1
    apply Fin.ext
    simp only [stage,bump]
    change k+1≤t at l
    omega

theorem land (q : state f (k+1)=.flight 0) (l : k+8≤t)
    (b : ∀u,k+3≤u → u<t → f u=blank) (c : f t=tip) (d : f (t+1)=peak) :
    hit f (t+1)=true := by
  have a : (stage k t).val=7 := by simp only [stage];omega
  rw [hit,emit,state,fly q (by omega) b,next,c,a,d]
  rfl

theorem detected (a : Starts p) (g : valid p e) (h : wins p w e) :
    hit (view p ((Queue.code p).row w)) (finish p e+1)=true := by
  have y := age p e
  have f := full g
  have q := launch (by omega) (ready p w e) (unlock a g h)
  obtain ⟨b,c,d⟩ := arrived g h
  exact land q (by unfold finish;omega) (fun u l r => b u (by omega) r) c d

end Rule30.TrackFlag.Walk.Duo.Small
