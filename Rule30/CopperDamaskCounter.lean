import Rule30.CopperDamaskPair

/-! At arbitrary address depth the two controller steps are split and feed. The generated broadcast is one bit of the selected counter. Toggling it always changes the compared array. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
open DoubleRelay.Bobbin
set_option Elab.async false

open Weave
open Weave.Counter (Cell Program pack order chosen address pending digit compared controller symbols)
variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n)) (k d : Nat)

def old := pack k (pending (order p s.pc) s k d)
def middle := pack k (digit (order p s.pc) s k d)
def fresh := pack k (compared (order p s.pc) s k d)
def target := address k (chosen (order p s.pc) s)
def bitValue := (chosen (order p s.pc) s).testBit (k-d)
def wrong := pack k (fun i =>
  Counter.feed (order p s.pc) (!bitValue p s k d) (digit (order p s.pc) s k d i))

theorem firstMode : Track.kind (controller p) (old p s k d)=.prefix := by
  rw [old,pack,Index.kind_array _ _ _ (Counter.positive k)]
  rfl

theorem nextMode (h : d<k+1) :
    Track.kind (controller p) (Track.step (controller p) (old p s k d))=.broadcast := by
  rw [old,(Counter.partition p s k d h).step,pack,Index.kind_array _ _ _ (Counter.positive k)]
  rfl

theorem chosenBit (h : d<k+1) :
    (middle p s k d).any (controller p).flag=bitValue p s k d := by
  have g := Index.broadcast _ _ (digit (order p s.pc) s k d) (controller p)
    ((target p s k).testBit d) (fun i _ => Counter.selectFlag p s k d i) (Index.fit _ _)
  exact g.1.trans (Index.mirror (k+1) _ d h)

theorem changedWord :
    (middle p s k d).flatMap ((controller p).output (!bitValue p s k d))=wrong p s k d :=
  Index.each _ _ _ _ (fun _ _ => rfl)

theorem different (h : d<k+1) : wrong p s k d≠fresh p s k d := by
  let o := order p s.pc
  let j := target p s k
  have g : j<Counter.width k := Index.fit _ _
  have u : j.testBit d=bitValue p s k d := Index.mirror (k+1) _ d h
  have q (l : Nat) : (Counter.summary o s k l j).1=true := by
    change (if o.down then Index.run j j l else Index.run j j l).1=true
    simp [Index.state]
  have z (f : Nat → Cell (Fin n)) :
      (pack k f)[j]?=some (f j) := by
    rw [pack,Index.array,List.getElem?_map,List.getElem?_range g];rfl
  intro e
  have b := congrArg (fun v : List (Cell (Fin n)) => v[j]?) e
  dsimp only [wrong,fresh] at b
  rw [z,z] at b
  have y := congrArg (fun x => x.test.1) (Option.some.inj b)
  have t : (Counter.feed o (!bitValue p s k d) (digit o s k d j)).test.1=false := by
    simp only [Counter.feed,Counter.digit,Counter.pending,Index.feed,u]
    cases o.down <;> cases bitValue p s k d <;> simp
  change (Counter.feed o (!bitValue p s k d) (digit o s k d j)).test.1=
    (Counter.summary o s k (d+1) j).1 at y
  rw [t,q] at y;contradiction

end Rule30.Copper.Damask
