import Rule30.TrackSpoolSwitchEarly

/-! Reuse of the full generated word. At T−12 the ordinary
Rule 30 row supplies the three products needed for the second
write and the actual final scanning bit. No input count or
source state is used to choose between those products. -/
namespace Rule30.TrackSpool.Switch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Cross (Kind)
set_option Elab.async false
set_option maxHeartbeats 2000000

def bank (P : Word) (p : Bool) : Kind → Word
  | .grow => piece P p true true
  | .blank => piece P p false true
  | .one => piece P p false false
def route (x : Row) (s : Nat) (z : Int) (r : Nat) (v : Kind) (i : Nat) (b : Bool) :=
  probe x s z r (3*i+v.rank) (if b then v.lamp else 1)
def sectionAt (P : Word) (x : Row) (s : Nat) (z : Int) (p f y : Bool) :=
  let g := fun v => sample (route x s z (radius P) v) (text P f y (bank P p v))
  g .grow ++ g .blank ++ g .one
def line (P : Word) (x : Row) (s : Nat) (z : Int) (p f y : Bool) : Nat → Word
  | 0 => []
  | n+1 => sectionAt P x s z p f y ++ line P x s (Cross.lower z (radius P)) p f y n
def reused (P : Word) (x : Row) (s : Nat) (z : Int) (t : Nat) (y : Bool) : Config P :=
  let f := cursor x s z (radius P) t
  ⟨Weave.slot f,line P x s (Cross.lower z (radius P)) (phase t) f y (count t)⟩

variable {P w bs : Word} {h t s : Nat} {z : Int} {x : Row} {p q b : Bool}

theorem slot (g : Cross.Live x s z q (radius P) (b::bs)) (a : P≠[])
    (p f y : Bool) (v : Kind) :
    sample (route (run x s) s z (radius P) v) (text P f y (bank P p v))=
      if v.on q b then text P f y (bank P p v) else [] := by
  have l : (text P f y (bank P p v)).length≤capacity P := by
    cases v <;> exact supplied _ _ _ _ _ _
  apply recorded a l
  intro i e c
  have k : v.rank≤2 := by cases v <;> decide
  have d : 3*i+v.rank<radius P := by unfold radius;omega
  cases c
  · rw [route,if_neg Bool.false_ne_true,panel g d (by decide)]
    rfl
  rw [route,if_pos rfl,panel g d (by cases v <;> decide)]
  cases v <;> rfl

theorem output (g : Cross.Live x s z q (radius P) (b::bs)) (a : P≠[]) (p f y : Bool) :
    sectionAt P (run x s) s z p f y=text P f y (piece P p q b) := by
  simp only [sectionAt,slot g a]
  cases q <;> cases b <;>
    simp only [Kind.on,bank,Cross.bright,Cross.muted,Cross.small,Bool.not_true,Bool.not_false,
      Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte,List.append_nil,List.nil_append] <;>
    first | rfl | exact (empty _ _ _).symm

theorem complete (g : Cross.Live x s z q (radius P) bs) (a : P≠[]) (p f y : Bool) :
    line P (run x s) s z p f y bs.length=text P f y (writes P p q bs) := by
  induction bs generalizing z q with
  | nil => exact (empty _ _ _).symm
  | cons b bs ih =>
    rw [List.length_cons,line,output g a,ih (Cross.pass g).1,writes,join]

theorem dependent (g : Cross.Live x s z true (radius P) (laneBits h t w))
    (a : P≠[]) (e : P.length%2=0) (l : w.length=full h t) (y : Bool) :
    reused P (run x s) s z t y=Code.epoch (source P w) (2*(h+3)+y.toNat) := by
  have r : (select h t w).length=count t := List.length_ofFn
  simp only [reused,endAt g,epoch,after e l]
  rw [←r,complete (beginAt g) a]
  rfl

end Rule30.TrackSpool.Switch
