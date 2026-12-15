import Rule30.CompassPerchMount

/-!
The installed launch fits between the same two backgrounds for
every program and input. Its finite term depends only on the
calibration, starting address and initial word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open Ruler (frame)
open Queue (panel launch stop)
open CTS (Program)

def stamp (p : Program) (w : Word) := (panel p).P*launch (index p w 0) w
def half (p : Program) (w : Word) := stamp p w/2
def start (p : Program) (w : Word) := base p w-126*↑(half p w)+1

theorem even (p : Program) (w : Word) : stamp p w=2*half p w := by
  have g : stamp p w%2=0 := by
    change Tally.period (Queue.data p).length*2^4*launch (index p w 0) w%2=0
    rw [Nat.mul_right_comm,Nat.mul_mod]
    simp
  unfold half
  omega

theorem lower (p : Program) (w : Word) (i : Int) (h : i<start p w) :
    ready p w i=Watched.Control.wall.read (start p w-i-1).toNat := by
  change frame (raw p w) (stamp p w) i=_
  have e : frame (raw p w) (stamp p w) i=frame (wall (base p w)) (stamp p w) i := by
    rw [even]
    unfold start at h
    apply light_cone
    intro j _ hi
    rw [raw,if_pos (by omega)]
  rw [e,even,advance,Watched.Control.wall_read,
    ←atOffset (base p w+29*↑(half p w))]
  rw [wall,wall]
  congr 2
  unfold start at *
  omega

theorem upper (p : Program) (w : Word) (i : Int) (h : stop p<i) :
    ready p w i=false := by
  have a := (panel p).geometry 0
  have b : (panel p).source= -2 := rfl
  have hi : (panel p).tap 0≤i := by unfold stop at h;omega
  rw [ready,Queue.Splice.deck,(board p w).preserved _ _ hi]
  have z : ∀ j>stop p, (panel p).e.seed j=false := HeadSplit.above _ _
  change (panel p).stream _ _=_
  rw [(panel p).fromSeed]
  exact (Pulse.dark z _).2 _ h

def patch (p : Program) (w : Word) :=
  List.ofFn fun i : Fin (stop p+1-start p w).toNat =>
    ready p w (start p w+↑i.val)

def code (p : Program) : Encoding where
  left := Watched.Control.wall
  right := Watched.code.right
  start := start p
  data := patch p

theorem encoded (p : Program) (w : Word) : (code p).row w=ready p w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    exact (lower _ _ _ h).symm
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show start p w+↑(i-start p w).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [upper _ _ _ (by omega)]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Perch
