import Rule30.LampStopOctaveWatchClock

/-!
At every generated bit, the remaining commands and the receiver cap
are still available on the same orbit. Assigning just that bit leaves
the two western regions unchanged.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open HiddenTile.Restart (under Past)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter
open Wander (Cmd space shift time value code Live remain)
open Tally (Placed mark)
open Ruler (frame)
open Lookup (Flight pin)

structure Pending (x : Row) (i : Int) (T : Nat) (v : List Cmd) (d : Bool) : Prop where
  live : Live x (i-519) d v
  fits : i-↑(space v)= -(↑T:Int)
  west : ∀r : Int,r<(-519:Int)-↑T → x r=under (Dock.tone (531+shift v)) (-519) T wall r
  inner : 535<i

variable {x : Row} {d b : Bool} {i j : Int} {T : Nat} {u v : List Cmd} {p : Nat}

theorem trim (h : Placed x j p (code (u++v)++[.sample])) :
    Placed x j p (code u++[.sample]) := by
  rw [(Wander.algebra true u v).2.2.2.2.1,List.append_assoc,Wander.rotate v,
    show Tally.Section.sample::remain v=[.sample]++remain v by rfl,←List.append_assoc] at h
  exact Wander.take h

def instant (d : Bool) (u : List Cmd) := 514+time d u
def contact (j : Int) (d : Bool) (u : List Cmd) := j-161-↑(space u)+↑(time d u)

theorem Ready.waiting (h : Ready x j T (u++v) d) (e : 535<contact j d u)
    (l : instant d u≤T) :
    Pending (run x (instant d u)) (contact j d u) (T-instant d u) v (value d u) := by
  have a := h.fits
  unfold Fits at a
  obtain ⟨w,s,_,z,_⟩ := Wander.algebra d u v
  rw [w] at a
  have g := Wander.enter h.cold h.edge
  have r := (Watch.clock h.edge (trim h.cold (u:=u) (v:=v))).1
  have b : Tap.value (Lane.a.state (pin d))=d := by cases d <;> rfl
  have c : Lane.a.offset (pin d)+mark (Lane.a.state (pin d))=514 := by cases d <;> rfl
  rw [b,c] at g r
  rw [show Lane.a.phase=4 by rfl] at r
  have f := g.go (u:=u)
  rw [←Ruler.add] at f
  have k := f.physical
  rw [show j-1194-↑(space u)+↑(514+time d u:Nat)=contact j d u-519 by unfold contact;omega] at k
  refine ⟨k,?_,h.remains (by omega) (by unfold instant;omega) ?_,e⟩
  · unfold contact instant at *
    omega
  rw [s]
  unfold instant
  omega

theorem Pending.raw (h : Pending x i T v d) : x i=d := by
  have g := h.live.1.raw
  rwa [Int.sub_add_cancel] at g

theorem Pending.set (h : Pending x i T v d) (e : Bool) : Pending (put x i e) i T v e := by
  have g := h.live.write e
  rw [Int.sub_add_cancel] at g
  refine ⟨g,h.fits,?_,h.inner⟩
  intro r l
  have v1 := h.inner
  rw [put,if_neg (by omega),h.west _ l]

theorem Pending.opened (h : Pending x i T (.bare::v) d) :
    Bridge.Arrival x (i-519) 531 (Tap.out d) (Tap.delay d) ∧
    Placed x (i-519) 531 (code v++[.sample]) := by
  obtain ⟨z,e⟩ := h.live.1.exit
  refine ⟨⟨e,z,by cases d <;> decide⟩,?_⟩
  rw [Wander.rotate]
  exact h.live.2

theorem Pending.arrive (h : Pending x i T ((.bare::u)++v) d) (f : Flight d (.bare::u) i b) :
    Path.Report x 0 (time d (.bare::u)) b ∧ Tap.Core (run x (time d (.bare::u))) (-519) b := by
  have a := f.distance
  rw [space,show Cmd.bare.space=1194 by rfl] at a
  have y := (h.live.go (u:=.bare::u)).physical
  rw [f.result,show i-519-↑(space (.bare::u))+↑(time d (.bare::u))= -519 by
    have := f.distance;omega] at y
  have z := h.opened
  have q : Tap.delay d+mark (Tap.out d)=Cmd.bare.ticks d := by cases d <;> rfl
  have r : Tap.value (Tap.out d)=Cmd.bare.apply d := by cases d <;> rfl
  have k := h.inner
  have g := Wander.station z.1 (trim z.2 (u:=u) (v:=v)) (r:=time d (.bare::u))
    (by rw [q,r,time]) (i:=0) (by omega) (by omega)
  rw [r] at g
  exact ⟨by rw [←f.result];exact g,y.1⟩

theorem Pending.first (h : Pending x i T ((.bare::u)++v) d) (f : Flight d (.bare::u) i true) :
    Watch.first x (time d (.bare::u)) := by
  obtain ⟨a,b⟩ := h.arrive f
  exact ⟨accept b ((a.2.1 true).mpr rfl),fun t l g => a.1 t l true (tail g)⟩

theorem Pending.none (h : Pending x i T (.bare::v) d) (f : Flight d (.bare::v) i false)
    (t : Nat) : ¬detector.fires (run x t) := by
  have s := h.fits
  have a : time d (.bare::v)=T := by have := f.distance;omega
  have g := h.opened
  have w := (clock g.1 g.2).2
  rw [show Tap.delay d+mark (Tap.out d)=Cmd.bare.ticks d by cases d <;> rfl,
    show Tap.value (Tap.out d)=Cmd.bare.apply d by cases d <;> rfl,←time,a] at w
  have r : Past (run x T) (-519) := by
    apply Dock.restore (j:=-519) (p:=531+shift (.bare::v)) (y:=wall) h.west
    intro k l
    rw [space,show Cmd.bare.space=1194 by rfl] at s
    rw [show (-519:Int)-↑T=i-519-↑(space v)-1194 by omega]
    exact (w k l).rephase (by rw [shift,show Cmd.bare.phase=13 by rfl];omega)
  obtain ⟨m,y⟩ := Pending.arrive (v:=[]) (by simpa using h : Pending x i T ((.bare::v)++[]) d) f
  rw [a] at m y
  rcases Nat.lt_trichotomy t T with l | rfl | l
  · exact fun z => m.1 t l true (tail z)
  · exact fun z => Bool.noConfusion ((m.2.1 true).mp (tail z))
  rw [show t=T+(t-T) by omega,run_add]
  exact quiet y r _ (by omega)

end Rule30.LampStop.Octave.Watch
