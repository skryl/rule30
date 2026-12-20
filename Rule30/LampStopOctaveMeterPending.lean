import Rule30.LampStopOctaveMeterState

/-!
The same residual cap works for either sign. A bare first command
still leaves the 536 detector cells untouched until arrival. For
negative results we only need nine ticks past the scheduled cutoff.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open HiddenTile.Restart (Past under)
open Grid.Revisit.PhaseCounter
open Wander (Cmd space shift time value code)
open Tally (Placed mark)
open Ruler (frame)
open Watch (Pending)
open Lookup (Flight)

variable {x : Row} {A B X T : Nat} {u : List Job} {q r : List Cmd} {d : Bool} {i : Int}

theorem Ready.waiting (h : Ready x A B X u) (s : layout B u=q++r)
    (e : 535<site (origin A u.length) A B X q) (l : track A B X q≤last A B u.length) :
    Pending (run x (track A B X q)) (site (origin A u.length) A B X q)
      (last A B u.length-track A B X q) r (value true q) := by
  have a := alignment A B u
  obtain ⟨m,p,_,n,_⟩ := Wander.algebra true q r
  have w := h.cold
  rw [s] at w
  have k := (Watch.clock h.launch (Watch.trim (u:=q) (v:=r) w)).1
  have b := (Watch.clock h.launch h.cold).2
  rw [show Tap.value .low=true by rfl,show mark .low=500 by rfl] at k b
  rw [a] at b
  have f : (24+shift (layout B u)+13+track A B X q)%34=(531+shift r)%34 := by
    rw [s,p]
    unfold track
    omega
  refine ⟨h.live s,?_,?_,e⟩
  · unfold site
    rw [s,m] at a
    omega
  apply Dock.restore (p:=24+shift (layout B u)+13)
  · intro i z
    rw [h.west _ (by omega),plate,Tally.untouched _ _ _ _ _ (.inl
      (by rw [(Wander.sizes _).2.2];omega)),back,
      show last A B u.length=track A B X q+(last A B u.length-track A B X q) by omega,
      Watch.split_cover _ _ _ _ f,Nat.add_sub_cancel_left]
  intro r1 g
  rw [show (-519:Int)-↑(last A B u.length-track A B X q:Nat)-↑(track A B X q)=
    -519-↑(last A B u.length) by omega]
  apply b
  rw [s,n]
  unfold track at g
  omega

theorem retained (h : Pending x i T (.bare::r) d) (l : T≤time d (.bare::r)) :
    Past (run x T) (-519) := by
  have s := h.fits
  have g := h.opened
  have w := (Watch.clock g.1 g.2).2
  rw [show Tap.delay d+mark (Tap.out d)=Cmd.bare.ticks d by cases d <;> rfl,
    show Tap.value (Tap.out d)=Cmd.bare.apply d by cases d <;> rfl,←time] at w
  apply Dock.restore (j:=-519) (p:=531+shift (.bare::r)) (y:=Watch.wall) h.west
  intro k a
  rw [space,show Cmd.bare.space=1194 by rfl] at s
  rw [show (-519:Int)-↑T=i-519-↑(space r)-1194 by omega]
  exact (w k (by omega)).rephase (by rw [shift,show Cmd.bare.phase=13 by rfl];omega)

theorem miss (h : Pending x i T (.bare::r) d) (v : value d (.bare::r)=true)
    (l : T=time d (.bare::r) ∨ T+3060≤time d (.bare::r)) (t : Nat) :
    ¬detector.fires (run x t) := by
  have s := h.fits
  have p := retained h (by omega)
  rcases l with l | l
  · have f : Flight d (.bare::r) i true := ⟨by omega,v⟩
    obtain ⟨m,y⟩ := Watch.Pending.arrive (v:=[])
      (by simpa using h : Pending x i T ((.bare::r)++[]) d) f
    rw [←l] at m y
    exact no_hit m y p t
  apply stopped p _ t
  have g := h.opened
  obtain ⟨o,q1,_,_,f,w⟩ := Wander.shadow g.1 g.2
  rw [show Tap.delay d+mark (Tap.out d)=Cmd.bare.ticks d by cases d <;> rfl,
    show Tap.value (Tap.out d)=Cmd.bare.apply d by cases d <;> rfl,←time] at f
  have m : mark o≤514 := by cases o <;> decide
  have y := h.inner
  rw [space,show Cmd.bare.space=1194 by rfl] at s
  intro n z hit
  have j := Tally.installed (fun _ => false) (i-519) (531+n) (code r++[.sample])
  apply Wander.dark (i:=0-↑n) j (by omega) (by rw [(Wander.sizes _).2.2];omega) false
  intro k b1
  have e := w (u:=n) (i:=0-↑n+↑k) j (by omega) (by omega) (by omega) (by omega)
  rw [←e,frame,show (0:Int)-↑n+↑k+↑n=0+↑k by omega]
  exact hit k b1

end Rule30.LampStop.Octave.Meter
