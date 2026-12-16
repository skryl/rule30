import Rule30.CopperSkeinBoard

/-! The two readings equal consecutive Bobbin heads in the third turn. The second reading selects an actual append of 00110. The edited copy corresponds to the input with that pair's first bit complemented. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open ForwardLoom.Bobbin (source Z)
open ForwardLoom.Bobbin.Fifo hiding State
open ForwardLoom.Bobbin.Fifo.Lace (Pairs tag)
open HiddenTile.Ivy.Fifo (line takeOne table)

def writes (r : Nat → Row) (u p : Pairs) :=
  let t := Lace.locate p u
  let s := line source (Lace.start u)
  let x := beforeBit r u p
  let y := afterBit r u p
  ∃ f g, s (t+2)=x::f ∧ s (t+3)=y::g ∧
    y::g=f++(if x then [false] else []) ∧
    s (t+4)=g++(if y then Z else [])

theorem served (p v : Pairs) (a b : Bool) (r : Nat → Row)
    (h : beforeBit r (tag p v a b) p=a)
    (q : afterBit r (tag p v a b) p=((!a)&&b)) :
    writes r (tag p v a b) p := by
  let u := tag p v a b
  let j := Lace.locate p u
  have f := (Lace.both p v a b).1
  have c : Lace.front u (j+3) ((!a)&&b) :=
    Lace.field p v a b _ _ (by cases a <;> cases b <;> decide +kernel)
      (by cases a <;> cases b <;> decide +kernel)
  have l := Lace.selected p false u
  change table source (j+2)=[false] ∧ table source (j+3)=Z at l
  obtain ⟨z,d⟩ := f
  obtain ⟨w,e⟩ := c
  change line source (Lace.start u) (j+2)=a::z at d
  unfold writes
  dsimp only
  rw [h,q]
  refine ⟨z,w,d,e,?_,?_⟩
  · rw [←e,HiddenTile.Ivy.Fifo.tick,d,l.1]
    cases a <;> simp [takeOne]
  change line source (Lace.start u) (j+4)=_
  rw [HiddenTile.Ivy.Fifo.tick,e,l.2]
  cases a <;> cases b <;> simp [takeOne]

theorem schedule (p v : Pairs) (a b : Bool) :
    (tag p v a b).length=(tag p v (!a) b).length ∧
    Lace.locate p (tag p v a b)=Lace.locate p (tag p v (!a) b) := by
  simp [tag,Lace.locate,Lace.secondEnd,Lace.shape]

theorem heads {p : Pairs} (g : Lace.same p) (v : Pairs) (a b : Bool) :
    let u := tag p v a b
    writes (live u) u p ∧ writes (afterEdit u p) (tag p v (!a) b) p := by
  have e := unedited g v a b
  have z := edited g v a b
  refine ⟨served p v a b _ e.1 e.2.2,served p v (!a) b _ ?_ ?_⟩
  · dsimp only [beforeBit,trial]
    rw [←(schedule p v a b).1]
    exact z.1
  dsimp only [afterBit]
  rw [←(schedule p v a b).1,Bool.not_not]
  exact z.2.2

end Rule30.Copper.Skein
