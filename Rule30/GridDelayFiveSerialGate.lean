import Rule30.GridDelayFiveSerial

/-!
The low three digits do an actual negative Toffoli update in
two ticks. Its output drives a neighbor and later steers two
different writes on the high ray. The same results hold after
one arbitrary change to the intermediate bit.
-/
namespace Rule30.Grid.DelayWord.Five.Serial
open Ruler (frame)
open HiddenTile (Strip)
open Receiver (evolved)

def middle (x : Row) := x (-25) ^^ (x (-22) && !(x (-23)))
def carry (b d p v : Bool) := b ^^ d ^^ (d && p && v)
def mix (b d p v : Bool) := b ^^ (d || !p) ^^ v

theorem launch (m : Nat) :
    let x := tick m
    let y := frame x 2
    y (-22)=x (-22) ∧ y (-23)=x (-23) ∧ y (-24)=x (-24) ∧
    y (-25)=middle x ∧
    frame x 3 (-26)=(y (-26) ^^ (middle x || x (-24))) := by
  let x := tick m
  have g : seen x := (marker _).mpr (by omega)
  have w := long g.2 5 (by decide)
  have d : operation x (-22) := by
    have h := (w 0 (by decide)).2.2.2
    rwa [Nat.mul_zero,Ruler.origin] at h
  have a : frame x 2 (-22)=x (-22) := held g.2 2 (by decide)
  have b : frame x 2 (-23)=x (-23) := d.2.2.1
  have c : frame x 2 (-24)=x (-24) := d.2.2.2.1
  have e : frame x 2 (-25)=middle x := by
    have z : frame x 2 (-25)=(x (-25) ^^ enabled (x (-22)) (x (-23)) (x (-24))) :=
      d.2.2.2.2
    have q : x (-24)=(x (-23) && !(x (-22))) := (read m).1
    rw [z,q,middle]
    exact (show ∀ u v w : Bool,(u ^^ enabled v w (w && !v))=(u ^^ (v && !w)) by decide) _ _ _
  refine ⟨a,b,c,e,?_⟩
  change (frame x 2 (-26) ^^ (frame x 2 (-25) || frame x 2 (-24)))=_
  rw [c,e]

def configured (t : Nat) (v : Bool) :=
  let z := evolved 2 (word t)
  if z.testBit 4=v then z else z ^^^ 16

set_option maxRecDepth 4096 in
set_option maxHeartbeats 14000000 in
theorem table : ∀ j : Fin 16,∀ v : Bool,
    let x := word j.val
    let b := x.testBit 0 ^^ x.testBit 6 ^^ x.testBit 4 ^^ (x.testBit 5 && x.testBit 4)
    let d := x.testBit 7
    let p := x.testBit 6
    let y := configured j.val v
    (evolved 234 y).testBit 0=carry b d p v ∧
    (evolved 346 y).testBit 0=mix b d p v ∧
    (evolved 510 y).testBit 4=(v ^^ d) := by
  decide +kernel

theorem configure (m : Nat) (v : Bool) :
    Strip (replace (frame (tick m) 2) (-25) v) (-29) 1025 (configured m v) := by
  have g : Strip (frame (tick m) 2) (-29) 1025 (evolved 2 (word m)) :=
    Receiver.cone (extend (forever m) 1029) 2
  have a : frame (tick m) 2 (-25)=(evolved 2 (word m)).testBit 4 := g 4 (by decide)
  let y := frame (tick m) 2
  unfold configured
  dsimp only
  split
  next h =>
    have e : replace y (-25) v=y := by
      funext i
      by_cases b : i= -25
      · rw [b,replace,if_pos rfl,←h,←a]
      rw [replace,if_neg b]
    exact e.symm ▸ g
  next h =>
    have e : replace y (-25) v=Receiver.flip y (-25) := by
      funext i
      rw [replace,Receiver.flip]
      split
      next b =>
        rw [b]
        exact (show ∀ x z : Bool,x≠z → z= !x by decide) _ _ (by unfold y;rw [a];exact h)
      rfl
    rw [show replace (frame (tick m) 2) (-25) v=Receiver.flip y (-25) from e]
    exact Receiver.toggle g 4

/-- Replace one intermediate site. The other cells are untouched. -/
theorem choose (m : Nat) (v : Bool) :
    let x := tick m
    let y := replace (frame x 2) (-25) v
    let d := x (-22)
    let p := x (-23)
    frame y 1 (-26)=(frame x 2 (-26) ^^ (v || x (-24))) ∧
      frame y 234 (-29)=carry (high x) d p v ∧
      frame y 346 (-29)=mix (high x) d p v ∧
      frame y 510 (-25)=(v ^^ d) := by
  have f := table ⟨m%16,by omega⟩ v
  have g := configure m v
  have h := (forever m).1
  dsimp only at f ⊢
  rw [reduce,show configured (m%16) v=configured m v by unfold configured;rw [reduce]] at f
  have a : tick m (-22)=(word m).testBit 7 := h 7 (by decide)
  have b : tick m (-23)=(word m).testBit 6 := h 6 (by decide)
  have c : tick m (-24)=(word m).testBit 5 := h 5 (by decide)
  have d : tick m (-25)=(word m).testBit 4 := h 4 (by decide)
  have e : tick m (-29)=(word m).testBit 0 := h 0 (by decide)
  constructor
  · let y := replace (frame (tick m) 2) (-25) v
    change (y (-26) ^^ (y (-25) || y (-24)))=_
    unfold y
    rw [replace,if_neg (by decide),replace,if_pos rfl,replace,if_neg (by decide),
      (launch m).2.2.1]
  rw [high,a,b,c,d,e]
  exact ⟨((Receiver.cone g 234) 0 (by decide)).trans f.1,
    ((Receiver.cone g 346) 0 (by decide)).trans f.2.1,
    ((Receiver.cone g 510) 4 (by decide)).trans f.2.2⟩

theorem serial (m : Nat) :
    let x := tick m
    let d := x (-22)
    let p := x (-23)
    let v := frame x 2 (-25)
    v=middle x ∧ frame x 236 (-29)=carry (high x) d p v ∧
      frame x 348 (-29)=mix (high x) d p v ∧ tick (m+1) (-25)=(v ^^ d) := by
  let y := frame (tick m) 2
  have e : replace y (-25) (y (-25))=y := by
    funext i
    by_cases b : i= -25
    · rw [b,replace,if_pos rfl]
    rw [replace,if_neg b]
  have g := (choose m (frame (tick m) 2 (-25))).2
  unfold y at e
  rw [e,←Ruler.add,←Ruler.add,←Ruler.add] at g
  have h : tick (m+1)=frame (tick m) 512 := by rw [tick,Nat.mul_succ,Ruler.add,tick]
  dsimp only
  rw [h]
  exact ⟨(launch m).2.2.2.1,g⟩

end Rule30.Grid.DelayWord.Five.Serial
