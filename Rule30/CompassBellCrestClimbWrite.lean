import Rule30.CompassBellCrestClimbInk

/-!
The output function below is local to one parent and the phase
and rank registers. Reading its bare child values works even
when their next label is irrelevant because no further output
is possible.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
open Pulse (Word)
open Plan (Target Slot erase pack)
open Aligned (after colours)

def children (s : Phase) (f : Int → Int) : Key → List Key
  | some ((q,r),true) =>
    ink (tone s) (lane s (f r)) (f r) (pack target.width (target.prog.rules q))
  | _ => List.replicate target.width none

variable (s : Phase) (f : Int → Int) (d : Phase → Int)

theorem width (z : Key) : (children s f z).length=target.width := by
  rcases z with _|⟨⟨q,b⟩,_|_⟩
  · simp [children]
  · simp [children]
  rw [children,inkLength,Plan.pack_length (target.fits _)]

theorem crossing (q : Phase) (r : Int) (u : List Slot)
    (b : Valid d f r (colours target q (erase u))) :
    ink (tone s) (lane s (f r)) (f r) (target.scan q u).cells =
      (ink d q r u).flatMap (children s f) := by
  induction u generalizing q r with
  | nil => rfl
  | cons z u ih =>
    have empty (q : Phase) : Aligned.shift target q 0=q :=
      Aligned.still target q 0 (Nat.zero_mod _)
    have zero (q : Phase) : rank (tone s) q []=0 := rfl
    cases z with
    | none =>
      simp only [Target.scan,ink,List.flatMap_cons,children,inkAppend,Plan.erase_pack,
        List.length_nil,zero,Int.add_zero,empty]
      rw [ih _ _ b]
      simp [pack,gaps]
    | some z =>
      simp only [Target.scan,ink,List.flatMap_cons,inkAppend,Plan.erase_pack]
      cases z with
      | false =>
        simp only [Target.emit,Bool.false_eq_true,if_false,List.length_nil,zero,Int.add_zero,
          empty,children]
        rw [ih _ _ b]
        simp [pack,gaps]
      | true =>
        change Valid d f r (q::colours target (target.inc q) (erase u)) at b
        rw [Valid] at b
        have t := offset s q (f r)
        rw [show target.emit q true=target.prog.rules q by rfl,t.1,t.2,
          ←b.1,ih _ _ b.2]
        rfl

theorem bare (q : Phase) (r : Int) (u : List Slot) :
    (target.scan q u).cells=((ink d q r u).flatMap (children s f)).map strip := by
  induction u generalizing q r with
  | nil => rfl
  | cons z u ih =>
    rcases z with _|(_|_) <;>
      simp only [Target.scan,ink,List.flatMap_cons,children,List.map_append,erased,←ih,
        List.map_replicate] <;> rfl

theorem flagged (z : target.Frame) (h : f 0=0) (b : Valid d f 0 (Aligned.roots target z))
    (a : (target.advance z).q=s) :
    tagged (tone s) (target.advance z)=(tagged d z).flatMap (children s f) := by
  have g := crossing s f d z.q 0 z.cells b
  rw [h,laneZero] at g
  rw [tagged,a];exact g

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
