import Rule30.TagRelaySixteenSwitchRun

/-! Twenty-four synchronized programs give a no-op, one swap of
each cyclic distance, and one directed merge of every nonzero
offset. Framing rotations move their endpoints to any required pair. -/
namespace Rule30.TagRelay.Sixteen.Switch
open HiddenTile.Holly.Home.Four (Nibble shiftBy)
open Op (spin key wide)

def change (merge : Bool) (a b i : Nibble) : Nibble :=
  if i=a then b else if merge then i else if i=b then a else i

structure Card where
  source : Nibble
  target : Nibble
  script : Program
deriving Inhabited

private def table (k : Fin 24) : Card := [
  ⟨0,0,[spin 15,
    wide false,spin 7,key false,spin 5,key false,spin 2,wide false,spin 12,
    key false,spin 2,wide false,spin 11,wide true,spin 3,wide false,spin 3,
    wide true,spin 9,wide true,spin 15,key false,spin 7]⟩,
  ⟨0,1,[spin 8,
    key false,spin 5,key false,spin 13,wide false,spin 2,wide false,spin 8,
    wide false,spin 4,key false,spin 7,key false,spin 11,wide false,spin 6,
    wide false,wide false,spin 15,key false,key false]⟩,
  ⟨0,2,[spin 12,
    wide false,spin 3,key false,spin 3,key false,wide false,spin 14,
    key false,spin 5,wide false,spin 14,wide false,spin 4,wide false,spin 5,
    wide false,spin 13,key false,spin 2,key false,spin 4,key false]⟩,
  ⟨0,3,[spin 7,
    wide false,spin 5,wide false,spin 6,key false,spin 5,key false,spin 8,
    wide false,spin 1,key false,spin 14,key false,spin 12,wide false,spin 6,
    wide false,spin 3,wide false,spin 11,key false,spin 1,key false]⟩,
  ⟨0,4,[spin 3,
    wide false,spin 12,key false,spin 4,key false,spin 9,wide false,spin 6,
    wide false,spin 8,key false,wide false,spin 10,wide false,
    key false,spin 8,wide false,spin 13,key false,spin 6,key false]⟩,
  ⟨0,5,[spin 6,
    wide false,spin 10,key false,spin 2,wide false,spin 7,wide false,spin 12,
    key false,spin 7,key false,spin 1,wide false,spin 13,key false,spin 8,
    wide false,spin 2,wide false,spin 10,key false,spin 1,key false]⟩,
  ⟨0,6,[spin 13,
    wide false,spin 5,key false,spin 4,key false,spin 8,wide false,spin 7,
    key false,spin 2,wide false,spin 13,wide false,spin 6,wide false,spin 12,
    wide false,spin 4,key false,spin 3,key false,spin 2,key false]⟩,
  ⟨0,7,[spin 2,
    key false,spin 2,key false,key false,spin 9,wide false,spin 11,
    wide false,spin 9,wide false,spin 8,wide false,spin 10,wide false,spin 4,
    wide false,spin 10,key false,spin 2,key false,spin 12,key false]⟩,
  ⟨0,8,[spin 5,
    key false,spin 4,key false,spin 7,wide false,key false,spin 8,
    wide false,spin 14,wide false,spin 6,wide false,spin 12,wide false,spin 2,
    key false,spin 3,wide false,spin 15,key false,spin 3,key false]⟩,
  ⟨14,15,[spin 13,
    key false,spin 2,key false,spin 7,wide false,spin 15,key false,spin 4,
    wide false,spin 6,wide false,spin 5,wide false,spin 4,wide false,spin 8,
    key false,spin 4,wide false,spin 8,key true,spin 3,key false]⟩,
  ⟨10,12,[spin 3,
    wide false,spin 13,key false,spin 1,wide false,key false,spin 3,
    key false,spin 8,wide false,spin 14,key true,spin 3,wide false,spin 8,
    wide false,spin 7,key false,spin 10,key false,spin 9,wide false]⟩,
  ⟨12,15,[spin 2,
    key false,spin 8,key false,spin 4,wide false,spin 6,wide false,spin 7,
    key false,spin 7,wide false,spin 7,key true,spin 10,key false,spin 7,
    wide false,spin 12,wide false,spin 7,wide false,spin 2,key false]⟩,
  ⟨9,13,[spin 13,
    wide false,spin 11,key false,spin 9,key false,spin 3,key false,spin 2,
    wide false,spin 14,wide false,wide false,spin 4,key true,spin 12,
    wide false,spin 5,key false,spin 2,wide false,spin 4,key false]⟩,
  ⟨15,4,[spin 12,
    key false,spin 7,key false,wide false,spin 5,wide false,spin 7,
    wide false,spin 7,key false,spin 13,wide false,key true,spin 12,
    wide false,spin 8,key false,spin 6,key false,spin 2,wide false]⟩,
  ⟨4,10,[spin 14,
    wide false,spin 5,key false,spin 2,wide false,spin 7,wide false,spin 5,
    key false,spin 10,key false,spin 10,wide false,spin 3,key false,spin 7,
    key true,spin 6,wide false,wide false,spin 10,key false]⟩,
  ⟨10,1,[spin 2,
    key false,spin 11,wide false,spin 9,wide false,spin 5,wide false,spin 2,
    key false,spin 6,key false,spin 6,wide false,spin 15,wide false,spin 5,
    key true,spin 11,key false,spin 1,key false,spin 6,wide false]⟩,
  ⟨15,7,[spin 0,
    wide false,wide false,spin 8,key false,spin 14,key false,spin 8,
    wide false,spin 11,key false,spin 4,wide false,key false,spin 13,
    key true,spin 11,wide false,spin 3,key false,spin 7,wide false]⟩,
  ⟨1,10,[spin 3,
    wide false,spin 3,key false,spin 1,key false,spin 4,wide false,spin 9,
    wide false,spin 12,key false,spin 10,key false,spin 8,key true,spin 13,
    wide false,spin 9,wide false,spin 7,key false,wide false]⟩,
  ⟨4,14,[spin 7,
    key false,spin 2,key false,spin 10,wide false,spin 3,key false,spin 6,
    wide false,spin 13,wide false,spin 11,key true,spin 1,key false,spin 7,
    wide false,spin 5,key false,spin 5,wide false,spin 9,wide false]⟩,
  ⟨9,4,[spin 5,
    wide false,spin 6,wide false,spin 10,key false,spin 1,key false,spin 12,
    key false,spin 8,wide false,spin 8,wide false,spin 8,key true,spin 11,
    key false,spin 2,key false,spin 8,wide false,wide false]⟩,
  ⟨0,12,[spin 15,
    wide false,spin 9,key false,wide false,spin 1,wide false,spin 15,
    key false,spin 9,key false,spin 5,key true,spin 12,wide false,spin 3,
    wide false,spin 2,wide false,key false,key false,spin 8]⟩,
  ⟨2,15,[spin 15,
    wide false,spin 10,key false,spin 9,wide false,spin 1,wide false,spin 3,
    key false,spin 3,key false,spin 13,key true,spin 3,wide false,spin 6,
    wide false,spin 7,wide false,key false,spin 9,key false]⟩,
  ⟨10,8,[spin 14,
    key false,spin 6,key false,spin 13,key false,spin 3,wide false,spin 1,
    wide false,spin 1,wide false,spin 15,wide false,spin 7,key false,spin 12,
    wide false,spin 1,key false,spin 3,key true,spin 3,wide false]⟩,
  ⟨7,6,[spin 4,
    key false,spin 4,wide false,spin 8,key false,spin 6,key false,spin 2,
    wide false,spin 7,wide false,spin 12,key false,spin 5,wide false,spin 4,
    key true,spin 14,wide false,spin 12,wide false,spin 1,key false]⟩][k.val]!

set_option maxRecDepth 8000
set_option maxHeartbeats 64000000

private theorem size (k : Fin 24) :
    ticks (table k).script=6121 ∧ distance (table k).script=2544 := by
  decide +revert +kernel

private theorem act (k : Fin 24) (i : Nibble) :
    eval (table k).script i=change (decide (8<k.val)) (table k).source (table k).target i := by
  decide +revert +kernel

private def delta (a b : Nibble) := (b.val+16-a.val)%16

private def index (merge : Bool) (a b : Nibble) : Fin 24 :=
  let d := delta a b
  ⟨(if d=0 then 0 else if merge then d+8 else min d (16-d))%24,Nat.mod_lt _ (by decide)⟩

private def first (merge : Bool) (a b : Nibble) :=
  let k := index merge a b
  let start := if merge || decide (delta a b≤8) then a else b
  delta start (table k).source

def slot (merge : Bool) (a b : Nibble) : Program :=
  let r := first merge a b
  spin r::((table (index merge a b)).script++[spin (16-r)])

theorem cost (merge : Bool) (a b : Nibble) :
    ticks (slot merge a b)=6329 ∧ distance (slot merge a b)=2640 := by
  have e : first merge a b<16 := Nat.mod_lt _ (by decide)
  have q := size (index merge a b)
  simp only [slot,ticks,distance,ticks_append,distance_append,Op.ticks,Op.distance,q.1,q.2]
  omega

private theorem rotate (merge : Bool) (a b i : Nibble) :
    let k := index merge a b
    let r := first merge a b
    shiftBy (change (decide (8<k.val)) (table k).source (table k).target (shiftBy i r))
      (16-r)=change merge a b i := by
  decide +revert +kernel

theorem on_slot (merge : Bool) (a b i : Nibble) :
    eval (slot merge a b) i=change merge a b i := by
  simp only [slot,eval,eval_append,act,Op.act]
  exact rotate merge a b i

end Rule30.TagRelay.Sixteen.Switch
