import Rule30.CopperGuardForkAlarm

/-!
Fixed periodic tails. A phase choice among at most thirteen
additional links places the left patch boundary. This is shared
by all words using one socket. At the selected command the whole
physical row is the translated row of the mounted clock.
-/
namespace Rule30.Copper.GuardFork.Socket
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Tower.Sentry.Canal (Lower wall wall_read)

variable (q : Socket)
def spare := 13-(4+(q.links-q.tick))%13
def floor : Int := -41*↑q.spare
def cells := (↑q.width-q.station-q.floor-1).toNat
def patch (v : Word) := List.ofFn fun i : Fin q.cells => q.start v (q.floor+1+↑i.val)
def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := q.floor+1
  data := q.patch

theorem shifted (v : Word) : Lower (q.start v) q.floor 0 := by
  have g := (Coupler.downstream (q.left v) (q.links-q.tick+q.spare)).phase
    (u:=0) (by unfold spare;omega)
  have := q.reserved
  intro i
  rw [start,Copper.place,show q.station+(q.floor-↑i)=
    q.west-41*↑(q.links-q.tick+q.spare:Nat)-↑i by unfold floor west station;omega,g]

theorem support (v : Word) (i : Int) (h : ↑q.width-q.station≤i) : q.start v i=false := by
  rw [start,Copper.place,q.header _ _ (by omega),q.north _ (by omega)]

private theorem zeroTail (j : Nat) : (⟨[false],by decide⟩ : Period).read j=false := by
  simp [Period.read]

theorem installed (v : Word) : q.encoding.row v=q.start v := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding,patch]
  by_cases h : i≤q.floor
  · rw [if_pos (by omega),wall_read]
    have z := q.shifted v (q.floor+1-i-1).toNat
    rw [show q.floor-↑(q.floor+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show q.floor+1+↑(i-(q.floor+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,cells] at a
  rw [q.support v i (by omega)]
  exact zeroTail _

theorem physical (v : Word) (u : Nat) (i : Int) :
    Ruler.frame (q.encoding.row v) u (i-q.station)=Ruler.frame (q.seed v) u i := by
  rw [q.installed,Ruler.frame,Ruler.frame,start,Copper.translate]
  congr 1
  omega

theorem cross {u v : Word} (e : Queue.Binary.age 0 v=Queue.Binary.age 0 u+2^(q.command+1))
    (i : Int) (h : i≠q.origin) :
    run (q.start v) q.tick i=run (q.start u) q.tick i := by
  let j := q.station+i-↑q.tick
  have f (w : Word) : run (q.start w) q.tick i=Ruler.frame (q.seed w) q.tick j := by
    rw [start,Copper.translate,Ruler.frame,show j+↑q.tick=q.station+i by unfold j;omega]
  rw [f,f]
  by_cases s : j<q.ray
  · unfold seed Copper.plug
    rw [Copper.lower _ _ _ _ _ s,Copper.lower _ _ _ _ _ s]
  have a : q.ray<j := by
    have hp := q.place
    have hs := q.position
    unfold j at *
    omega
  apply Ruler.same (a:=j) _ _ _ (Int.le_refl j)
  intro k l
  rw [q.above _ _ (by omega),q.above _ _ (by omega),original,entry,e,←Nat.add_assoc]
  exact (q.clock.front _ _).2 _ (Int.lt_of_lt_of_le a l)

end Rule30.Copper.GuardFork.Socket
