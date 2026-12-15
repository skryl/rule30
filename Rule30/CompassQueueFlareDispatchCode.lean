import Rule30.CompassQueueFlareDispatchResult

/-! A finite patch with common endpoints for both initial ages.
The left boundary is rounded down by at most 142 cells to preserve
the phase of a single fixed exterior. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
open Pulse (Word)
open Fast (Clock)
open Column.Heartbeat (lost)

variable (u : Word) (b : Bool)

def cut := siteAt u-↑(due u)-(10*↑(due u)+32)
def startAt := site 0+143*((cut u-site 0)/143)
def endAt := siteAt u-↑(due u)-seed.tap (rank u+1)+3
def width := (endAt u-startAt u).toNat

theorem central : site 0≤startAt u ∧ startAt u≤cut u ∧ cut u<startAt u+143 := by
  rw [startAt,cut,location,site]
  omega

theorem west (i : Int) (h : i<cut u) :
    row u b i=bit (47+(i-site 0)) := by
  obtain ⟨a,j,p,g⟩ := Key.displacement (preparedAt u b)
  have l : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index true)=0 by rfl] at g
  have f : cut u≤a := by
    unfold cut
    rw [location]
    unfold Focus.station Key.address gate at g
    omega
  have d := (ready seed (stepNo u) (rank u) (baseAge u) (horizon u) (Binary.age 0 (tape u b))
    (enough u)).1
  change Base (row u b) (site 0) 47 at d
  let r := i-143*(↑(due u)+1)
  have y : r<site 0 := by
    unfold cut at h
    rw [location] at h
    unfold r site
    omega
  rw [p.1 _ (by omega),same (i:=Key.phase j+(i-a)) (j:=Key.phase j+(r-a))
    (by unfold r;omega),←p.1 _ (by unfold r;omega),d _ y]
  exact same (by unfold r;omega)

theorem east (i : Int) (h : endAt u≤i) : row u b i=false := by
  let a := Binary.age 0 (tape u b)
  let c := source seed (stepNo u) (rank u) (baseAge u) (horizon u) a
  have g : c.tap (rank u+1)=seed.tap (rank u+1) := by
    rw [show c=Focus.age (turn seed (stepNo u) (rank u)) (lead (rank u)
      (baseAge u+11*horizon u)+a) from rfl,Focus.location,turn,Focus.location]
  have v : c.tap (rank u+1)≤0 := by
    rw [g,Clock.tap,show seed.d=0 from rfl]
    omega
  have f : Focus.pos c (11*horizon u)=siteAt u-↑(due u) := by
    rw [siteAt,pin,←time]
    rfl
  rw [endAt,←g] at h
  change Focus.board c (11*horizon u) (rank u) i=false
  rw [Focus.before _ _ _ _ (by omega),Focus.shift,f]
  have z : 3≤i+(c.tap (rank u+1)-(siteAt u-↑(due u))) := by omega
  let p := i+(c.tap (rank u+1)-(siteAt u-↑(due u)))
  change (turn seed (stepNo u) (rank u)).row _ p=false
  rw [Clock.fixed _ _ _ (by change (0:Int)≤p;omega)]
  change seed.row _ p=false
  rw [Clock.fixed _ _ _ (by change (0:Int)≤p;omega),show seed.x=stock from rfl,
    stock,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 5<2^3)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private def assemble (a z : Word → Int) (x : Word → Row) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start := a
  data v := List.ofFn fun i : Fin (z v-a v).toNat => x v (a v+↑i.val)

private theorem patch (a z : Word → Int) (x : Word → Row) (v : Word)
    (ph : a v%143=site 0%143)
    (l : ∀ i<a v,x v i=bit (47+(i-site 0)))
    (r : ∀ i≥z v,x v i=false) : (assemble a z x).row v=x v := by
  funext i
  rw [Encoding.row]
  dsimp only [assemble]
  split
  · rename_i h
    rw [l _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show a v+↑(i-a v).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [r i (by omega)]
  simp [Watched.code,Period.read]

def code := assemble (fun w => startAt w.tail) (fun w => endAt w.tail)
  (fun w => row w.tail (w.headD false))

theorem installed : code.row (b::u)=row u b := by
  apply patch
  · change startAt u%143=_
    unfold startAt
    omega
  · exact fun i h => west u b _ (Int.lt_of_lt_of_le h (central u).2.1)
  exact east u b

theorem encoded :
    (∃ t,lost (code.row (b::u)) t) ↔
      Halts CTS.next target.marked (CTS.initial program (tape u b)) := by
  rw [installed,detector]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
