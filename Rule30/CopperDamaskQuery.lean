import Rule30.CopperDamaskRead

/-! Read an arbitrary truth table on the recomputed parity, gated by one polarity of the original carry. The carry is restored after each query. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
set_option Elab.async false

def twist (f : Lens) : Command :=
  match f false,f true with
  | false,false => id
  | true,true => Twill.lens false false
  | false,true => Twill.lens true false
  | true,false => Op.cycle.act

def undo (f : Lens) : Command :=
  if f false && !f true then Twill.lens false true else twist f

def view (f : Lens) : Lens := fun b => !b && (f false ^^ f true)

theorem clear (f : Lens) (s : State) : undo f (twist f s)=s := by
  unfold undo twist
  cases f false <;> cases f true <;> cases s <;> rfl

theorem truth (g b a : Bool) (f : Lens) :
    check (view f) (delta a (twist f (delta (!b) (pin g))))=((g==b) && f a) := by
  unfold check view early twist
  cases a <;> cases b <;> cases g <;> cases f false <;> cases f true <;> rfl

theorem twice (a : Bool) (s : State) : delta a (delta a s)=s := by
  cases a <;> cases s <;> rfl

theorem plus (a b : Bool) (s : State) : delta b (delta a s)=delta (a ^^ b) s := by
  cases a <;> cases b <;> cases s <;> rfl

theorem moves (a : List Bool) (s : State) :
    (a.map delta).foldl applyTo s=delta (acc id a) s := by
  induction a generalizing s with
  | nil => rfl
  | cons b a ih =>
    rw [List.map_cons,List.foldl_cons,ih,applyTo,plus,Twill.consAcc];rfl

def start (b : Bool) (f : Lens) (a : List Bool) :=
  [delta (!b),twist f]++a.map delta

def query (b : Bool) (f : Lens) (a : List Bool) :=
  start b f a++gate (view f)++a.map delta++[undo f,delta (!b)]

theorem startSize (b : Bool) (f : Lens) (a : List Bool) :
    (start b f a).length=2+a.length := by rw [start,List.length_append,List.length_map];rfl

theorem querySize (b : Bool) (f : Lens) (a : List Bool) :
    (query b f a).length=2*a.length+6 := by
  simp only [query,List.length_append,startSize,gate,List.length_map,List.length_cons,
    List.length_nil];omega

theorem restoreAll (b : Bool) (f : Lens) (a : List Bool) (s : State) :
    (query b f a).foldl applyTo s=s := by
  rw [query,List.foldl_append,List.foldl_append,List.foldl_append,Twill.carries,start,
    List.foldl_append,moves,moves,twice]
  change delta (!b) (undo f (twist f (delta (!b) s)))=s
  rw [clear,twice]

theorem emits (b g : Bool) (f : Lens) (a : List Bool) :
    check (view f) ((start b f a).foldl applyTo (pin g))=((g==b) && f (acc id a)) := by
  rw [start,List.foldl_append,moves]
  exact truth _ _ _ _

end Rule30.Copper.Damask
