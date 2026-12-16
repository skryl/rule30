import Rule30.CompassQueueDiagonal

/-!
A fixed physical site does escape the east-moving bound. The first
difference on column 0 is exactly the rightmost differing ray's
intercept time. Against a known prefix, two predetermined column
samples distinguish one, zero and the end of an arbitrary live
initial Queue. Each distinction time is sharp for the entire column.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal

open Pulse (Word)
open Ruler (frame)
open CTS (Program)

abbrev Column := Nat → Bool
def column (x : Row) : Column := fun t => run x t 0

theorem intercept {x y : Row} (t : Nat) (h : ∀ i> -(t:Int), x i=y i) :
    (column x t ^^ column y t)=(x (-↑t) ^^ y (-↑t)) := by
  have f : column x t=frame x t (-↑t) := by simp [column,frame,show -(t:Int)+(t:Int)=0 by omega]
  have g : column y t=frame y t (-↑t) := by simp [column,frame,show -(t:Int)+(t:Int)=0 by omega]
  rw [f,g]
  by_cases e : x (-↑t)=y (-↑t)
  · have u : ∀ i≥ -(t:Int), x i=y i := by
      intro i hi
      by_cases l : i= -(t:Int)
      · rw [l];exact e
      exact h _ (by omega)
    rw [Ruler.same u t _ (Int.le_refl _),e,Bool.xor_self,Bool.xor_self]
  have z (a b : Bool) (p : a≠b) : (a ^^ b)=true := by cases a <;> cases b <;> simp_all
  rw [z _ _ (Ruler.front (x:=x) (y:=y) ⟨e,h⟩ t).1,z _ _ e]

theorem earlier {x y : Row} {n : Nat} (h : ∀ i> -(n:Int), x i=y i)
    (t : Nat) (e : t<n) : column x t=column y t := by
  have f := Ruler.same (a:=-(n:Int)+1) (fun i hi => h i (by omega)) t (-↑t) (by omega)
  simpa [column,frame,show -(t:Int)+(t:Int)=0 by omega] using f

variable (q : Program)

/-- The index k crossing time in ordinary ticks at physical site 0. -/
def date (k : Nat) := (-(panel q).tap k).toNat

theorem position (k : Nat) : -(↑(date q k):Int)=(panel q).tap k := by
  have := horizon q k
  unfold date;omega

theorem rising {j k : Nat} (h : j<k) : date q j<date q k := by
  have := (panel q).decreasing h
  have a := position q j
  have b := position q k
  omega

theorem budget (k : Nat) : k<date q k ∧ date q k<2*((panel q).P*2^k) := by
  have a := horizon q k
  have b := position q k
  have d := ((panel q).e.bounds ((panel q).i+k)).2
  change 0-↑((panel q).e.distance ((panel q).i+k))< -(k:Int) at a
  change -(↑(date q k):Int)=0-↑((panel q).e.distance ((panel q).i+k)) at b
  rw [HeadContact.Train.spacing,Nat.pow_add,←Nat.mul_assoc (panel q).e.period] at d
  change k<date q k ∧ date q k<2*((panel q).e.period*2^(panel q).i*2^k)
  omega

def change (C : Column) (u : Word) (d : Nat) :=
  let t := date q (limit 0 u+d)
  C t ^^ column ((code q).row u) t

def read (C : Column) (u : Word) : Option Bool :=
  if change q C u 1 then some true
  else if change q C u 2 then some false else none

private theorem band (u v : Word) (d c : Nat) (h : body v=2^d*c) :
    ∀ i> -(↑(date q (limit 0 u+d)):Int),
      (code q).row (u++v) i=(code q).row u i := by
  rw [position,encoded,encoded]
  exact Siren.preservedBand (panel q) 0 u v d c h

private theorem changed (u v : Word) (d c : Nat) (h : body v=2^d*c) :
    change q (column ((code q).row (u++v))) u d=
      Siren.changed (panel q) ((panel q).deck 0 (u++v)) 0 u d := by
  unfold change
  dsimp only
  rw [intercept _ (band q u v d c h),position,encoded,encoded]
  rfl

theorem first (u v : Word) (b : Bool) :
    change q (column ((code q).row (u++b::v))) u 1=b := by
  rw [changed q u (b::v) 1 _ (twice _).symm,Siren.firstBit]

theorem second (u v : Word) :
    change q (column ((code q).row (u++false::v))) u 2=true := by
  rw [changed q u _ 2 (1+2*body v) (by simp [body,Bool.toNat];omega),Siren.secondBit]

theorem symbol (u v : Word) :
    read q (column ((code q).row (u++v))) u=v.head? := by
  cases v with
  | nil => simp [read,change]
  | cons b v =>
    rw [read,first]
    cases b
    · rw [second];rfl
    rfl

theorem sharp (u v : Word) (b : Bool) :
    let t := date q (limit 0 u+if b then 1 else 2)
    let x := column ((code q).row (u++b::v))
    let y := column ((code q).row u)
    (∀ s<t, x s=y s) ∧ x t≠y t := by
  dsimp only
  cases b
  · have g := second q u v
    unfold change at g
    exact ⟨earlier (band q u _ 2 (1+2*body v) (by simp [body,Bool.toNat];omega)),
      fun e => by simp at e;dsimp only at g;rw [e,Bool.xor_self] at g;contradiction⟩
  have g := first q u v true
  unfold change at g
  exact ⟨earlier (band q u _ 1 _ (twice _).symm),
    fun e => by simp at e;dsimp only at g;rw [e,Bool.xor_self] at g;contradiction⟩

def decode (C : Column) : Nat → Word
  | 0 => []
  | n+1 => let u := decode C n; u++(read q C u).toList

theorem decoded (w : Word) (n : Nat) :
    decode q (column ((code q).row w)) n=w.take n := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    have e := symbol q (w.take n) (w.drop n)
    rw [List.take_append_drop,List.head?_drop] at e
    rw [decode,ih,List.take_add_one]
    rw [e]

theorem stop (w : Word) (n : Nat) :
    let C := column ((code q).row w)
    read q C (decode q C n)=none ↔ w.length≤n := by
  have e := symbol q (w.take n) (w.drop n)
  rw [List.take_append_drop,List.head?_drop] at e
  dsimp only
  rw [decoded,e,List.getElem?_eq_none_iff]

theorem packed (p : Plan.Target) (u v : Word) :
    read (Siren.target p).prog (column (Siren.input p (u++v))) (Siren.encode u)=v.head? := by
  change read _ (column ((code _).row (Siren.encode (u++v)))) _=_
  rw [show Siren.encode (u++v)=Siren.encode u++Siren.encode v from siren.join u v, symbol]
  cases v <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal
