import Rule30.ForwardLoomRelayAllTrial

/-! Passive observations on the original Relay family. No such
observation is an input to the stationary alarm. -/
namespace Rule30.ForwardLoom.RelayAll
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (tape depth)

/-- Restore the western plate from the first 143 sites of this
family's launch region. The projection needs the region's location
but it has no clock argument. -/
def projection (m : Nat) (x : Row) : Row := fun i =>
  x (Feed.coord (path m) m (if i<8 then 8+(i-8)%143 else i))

theorem recover (m : Nat) (b : Bool) (u : Nat) (h : u≤depth m) :
    projection m (run (code.row (tape m b)) u)=run (Relay.code.row (tape m b)) u := by
  funext i
  rw [projection,upper m b _ (by dsimp [Feed.delay,Toggle.due];omega) _ (by split <;> omega)]
  split
  · have p (j : Int) (e : j≤165) :
        run (Relay.code.row (tape m b)) u j=bit (38+39*↑u+j) :=
      Memory.earlier (Memory.top m b) u (fun k hk =>
        Memory.noReport _ _ _ (.inr (by have := Memory.total m;dsimp [depth] at *;omega))) j e
    rw [p _ (by omega),p _ (by omega)]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    omega
  rfl

theorem prefixRead (m : Nat) (b : Bool) (u : Nat) (h : u≤depth m)
    (s : CTS.Config Relay.program) :
    Relay.Reading (projection m (run (code.row (tape m b)) u)) s ↔
      s=Relay.atStep (tape m b) u := by
  rw [recover _ _ _ h]
  exact Relay.source m b h s

theorem free (m : Nat) (b : Bool) (t : Nat) (i : Int) (e : 8+↑t≤i) :
    run (code.row (tape m b)) t (Feed.coord (path m) m i)=run (Relay.code.row (tape m b)) t i := by
  let j := Feed.shifts (path m).length (Feed.delay m)
  have a : run (Toggle.east (Relay.code.row (tape m b)) j) t (Feed.coord (path m) m i)=
      run (Relay.code.row (tape m b)) t i := by
    rw [Toggle.moving,Toggle.east,Feed.coord]
    simp [j]
  rw [←a]
  apply light_cone
  intro k lo _
  obtain ⟨r,rfl⟩ : ∃ r, k=Feed.coord (path m) m r :=
    ⟨k-143*↑j,by rw [Feed.coord];dsimp [j];omega⟩
  rw [Toggle.east,show Feed.coord (path m) m r-143*↑j=r by dsimp [j,Feed.coord];omega]
  exact upper m b 0 (by omega) r (by dsimp [Feed.coord] at lo;omega)

theorem moving (m : Nat) (b : Bool) (n : Nat) (i : Int) (e : 8+↑(depth m)≤i) :
    (Relay.orbit m b).row n i=
      run (code.row (tape m b)) (depth m+4*n) (Feed.coord (path m) m (i+↑(4*n:Nat))) := by
  rw [Relay.ordinary,free _ _ _ _ (by omega)]

theorem aliasResolved :
    Relay.code.row [false,true,false,true]=Relay.code.row [false,false,true,true] ∧
    Prefix.alarm.eventually (code.row [false,true,false,true]) ∧
    ¬Prefix.alarm.eventually (code.row [false,false,true,true]) := by
  refine ⟨rfl,(exact _).mpr Relay.alias.2.1,?_⟩
  exact fun h => (by decide : false≠true) ((fixed 0 false).2.mp h)

end Rule30.ForwardLoom.RelayAll
