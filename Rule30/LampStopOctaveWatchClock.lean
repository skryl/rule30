import Rule30.LampStopOctaveWatchAlarm

/-!
The inverse checkerboard cap can be divided at any clock tick. The
initial segment reveals the residual cap using the effective clock.
It imposes no constraint on the remaining launch bit.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open HiddenTile.Restart (rewind under)
open Grid.Revisit.PhaseCounter
open Wander (space shift time value code Cmd)
open Tally (mark Placed Section)
open Ruler (frame)

private theorem splice (p t n d : Nat) (z : Nat → Bool) :
    rewind (Dock.tone p) t (n+d) z=rewind (Dock.tone p) t n
      (rewind (Dock.tone p) (t+n) d z) := by
  induction n generalizing t with
  | zero => simp [rewind]
  | succ n ih =>
    rw [Nat.succ_add,rewind,rewind,show t+n.succ=t+1+n by omega,ih]

private theorem rephase (p q n d : Nat) (e : (p+n)%34=q%34) (z : Nat → Bool) :
    rewind (Dock.tone p) n d z=rewind (Dock.tone q) 0 d z := by
  have g (k : Nat) : rewind (Dock.tone p) (n+k) d z=rewind (Dock.tone q) k d z := by
    induction d generalizing k with
    | zero => rfl
    | succ d ih =>
      rw [rewind,rewind,Nat.add_assoc,ih,Dock.tone,Dock.tone,pair,pair,
        show (p+(n+k))%34=(q+k)%34 by omega]
  exact g 0

theorem split_cover (p q n d : Nat) (e : (p+n)%34=q%34) :
    under (Dock.tone p) (-519) (n+d) wall=
      under (Dock.tone p) (-519-↑d) n (under (Dock.tone q) (-519) d wall) := by
  funext i
  rw [under,under,splice,Nat.zero_add,rephase p q n d e,
    show ((-519:Int)-↑(n+d:Nat)-i-1).toNat=(-519-↑d-↑n-i-1).toNat by omega]
  congr 2
  funext k
  rw [under,show ((-519:Int)-↑d-(-519-↑d-↑k-1)-1).toNat=k by omega]

variable {x : Row} {d : Bool} {j : Int} {p t T : Nat} {s : State} {v : List Cmd}

theorem clock (a : Bridge.Arrival x j p s t) (b : Placed x j p (code v++[.sample])) :
    (p+shift v+(t+mark s+time (Tap.value s) v))%34=518%34 ∧
    ∀r,r<t+mark s+time (Tap.value s) v →
      Border (frame x r) (j-↑(space v)-1194) (p+shift v+13+r) := by
  obtain ⟨o,q,f,_,c,_⟩ := Wander.shadow a b
  have h := Wander.skip b
  rw [(Wander.sizes v).1,(Wander.sizes v).2.1] at h
  have g := Section.pass (a:=.sample) h.1 f rfl
  have w : mark o≤Section.sample.cost o := by cases o <;> decide
  have l : o.phase+mark o=518 := by cases o <;> decide
  have z := f.2.2
  exact ⟨by omega,fun k r => g.1 k (by omega)⟩

theorem Ready.clock (h : Ready x j T v d) :
    (4+shift v+(514+time d v))%34=518%34 ∧
    ∀r,r<514+time d v → Border (frame x r) (-519-↑T) (4+shift v+13+r) := by
  have a := Watch.clock h.edge h.cold
  rw [show Tap.value (Lane.a.state (Lookup.pin d))=d by cases d <;> rfl,
    show Lane.a.offset (Lookup.pin d)+mark (Lane.a.state (Lookup.pin d))=514 by
      cases d <;> rfl,show Lane.a.phase=4 by rfl,show j-↑(space v)-1194= -519-↑T from h.fits] at a
  exact a

theorem Ready.remains (h : Ready x j T v d) {n u q : Nat}
    (e : n+u=T) (l : n≤514+time d v)
    (f : (4+shift v+13+n)%34=q%34) :
    ∀r : Int,r< (-519:Int)-↑u → run x n r=under (Dock.tone q) (-519) u wall r := by
  apply Dock.restore (p:=4+shift v+13)
  · intro i b
    have a := h.fits
    unfold Fits at a
    rw [h.prep i (by omega),plate,Tally.untouched _ _ _ _ _ (.inl
      (by rw [(Wander.sizes _).2.2];omega)),cover,←e,split_cover _ _ _ _ f]
  intro r g
  rw [show (-519:Int)-↑u-↑n= -519-↑T by omega]
  exact h.clock.2 r (by omega)

end Rule30.LampStop.Octave.Watch
