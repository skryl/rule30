import Rule30.TrackSpoolDuoPathMarkRead

/-! The literal bitmap after two sifts. This comparison is valid
on arbitrary interleaved token arrangements, even when the first
axis has only one marker and the release restores the right bank. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 250000

def sift (d k : Bool) (a : Q) (w : Twin.Bank) :=
  (Twin.halve k a.hi (Twin.halve d a.lo w)).map (Twin.hit k)

theorem siftCons (d k : Bool) (a : Q) (t : Twin.Token) (v : Twin.Bank) :
    sift d k a (t::v)=value a (countGate d k t) :: sift d k (advance (countGate d k t) a) v := by
  rw [second,sift,Twin.halve,Twin.halve,List.map_cons]
  rfl

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g : Bool)

def axis := Twin.axis (p q)
def nextAxis := axis p (Pair.dest p q g)

def tape (single : Bool) (x : Row) (z : Int) (m k : Nat) :=
  let s := date p q m 2
  readout (Twin.symbols n) (radius p q) single (run x s) s (atStrip p q g z m) k

theorem measure (w : Twin.Bank) (lead : Bool)
    (e : Twin.mode (p q)=.prefix) (f : p (Pair.dest p q g)≠.halt)
    {single : Bool} (k : single=true → nextAxis p q g=axis p q)
    {y : Row} {s : Nat} {z : Int} {a : Q}
    (d : Slice y s z a (record p q g (Track.mark lead (w.map (Twin.Cell.token q))))) :
    readout (Twin.symbols n) (radius p q) single y s z w.length=
      sift (axis p q) (nextAxis p q g) a w := by
  induction w generalizing z a lead with
  | nil => rfl
  | cons t w ih =>
    rw [List.map_cons,LampStop.Bank.markHead] at d
    have u := advanceStrip d
    have h := Slice.head (v:=record p q g (Track.mark false (w.map (Twin.Cell.token q))))
      (u:=unit (Twin.symbols n) (radius p q) (gateAt p q g) (.cell lead (.token q t))) d
    have source : gateAt p q g (.cell lead (.token q t))=countGate (axis p q) (nextAxis p q g) t :=
      counted p q g e f t lead
    rw [List.length_cons,readout,ih _ u,readOne h,source,siftCons]
    intro r b
    rw [source,k r]
    exact same _ _ _

variable {p q} {x : Row} {z : Int} {u v : Twin.Bank} {single : Bool}

theorem displayed (d : Ready p q x z (symbols q u v))
    (e : Twin.mode (p q)=.prefix) (f : p (Pair.dest p q g)≠.halt)
    (k : single=true → nextAxis p q g=axis p q) :
    tape p q g single x z (symbols q u v).length u.length=
      sift (axis p q) (nextAxis p q g) zero u := by
  have a := d.live 2 g
  have b : record p q g (symbols q u v)=record p q g (Hit.left q u) ++
      record p q g (Hit.tail q v) := by
    rw [Hit.split,record,strip,List.flatMap_append];rfl
  rw [b] at a
  exact measure p q g u true e f k (original (v:=Hit.left q u)
    (u:=gateAt p q g) (Quad.head a))

end Rule30.TrackSpool.Duo.Twins.Path.Mark
