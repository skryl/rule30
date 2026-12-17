import Rule30.TrackFlagSlatePayload

/-! The same fourteen-state opening and closing control works
for the raw packet calendar. The first possible pause in each
epoch sees it idle. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Glide (Starts P)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {w : Word} {e j : Nat}

theorem gone (z : Duo.tag (view p ((Queue.code p).row w)) j=true) (l : j<date p e-3)
    (b : ∀u,j+3≤u → u<date p e-3-1 → view p ((Queue.code p).row w) u=Duo.blank) :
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
    Duo.Small.state f (date p e-3)=.idle (some (f (date p e-3-1))) := by
  let f := view p ((Queue.code p).row w)
  have a := age p e
  have h := Duo.Small.stored f (date p e-3)
  dsimp only
  change Duo.Small.state f _ = _
  cases g : Duo.Small.state f (date p e-3) with
  | idle b =>
    rw [g] at h
    cases b with
    | none => rw [Duo.Small.saved] at h;omega
    | some b => rw [Duo.Small.saved] at h;rw [h.2]
  | flight i =>
    rw [g,Duo.Small.saved] at h
    obtain ⟨j,z,v,_,b⟩ := h
    exact False.elim (gone z v fun u r d => b _ r (by omega))
  | pending =>
    rw [g,Duo.Small.saved] at h
    obtain ⟨j,z,v,b,_⟩ := h
    exact False.elim (gone (e:=e) z (by omega) b)

theorem detected (a : Starts p) (g : valid p e) (h : wins w e) :
    Duo.Small.hit (view p ((Queue.code p).row w)) (finish p e+1)=true := by
  have y := age p e
  have f := full g
  have q := Duo.Small.launch (by omega) (ready p w e) (unlock a g h)
  obtain ⟨b,c,d⟩ := arrived g h
  exact Duo.Small.land q (by unfold finish;omega) (fun u l r => b u (by omega) r) c d

theorem captured (a : Starts p) (w : Word) (t : Nat) :
    Duo.Small.hit (view p ((Queue.code p).row w)) (t+1)=true ↔
    ∃e,Slate.matchAt (P p) w e ∧ t=finish p e := by
  constructor
  · intro h
    obtain ⟨k,g,y,b⟩ := reported (Duo.Small.safe h)
    exact ⟨k,⟨g,y⟩,b⟩
  rintro ⟨k,⟨g,y⟩,rfl⟩
  exact detected a g y

end Rule30.TrackFlag.Walk.Feed
