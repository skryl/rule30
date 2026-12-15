import Rule30.DoubleRelayPulseSerialEdit
import Rule30.DoubleRelayFrameInput

/-! Decode each record from the first three serial digits and its measured
gate. Consume eleven readings per record and no other state. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


open Fold Fold.Frame
open Blocks (Program Report clean labels)
open Fixed (Bits gate)
set_option maxRecDepth 2600

def bit (pre : Tape) (i : Digit) := decide (2≤i.val) ^^ mask pre
def role (i j k : Digit) := decode (bit [] i) (bit [i] j) (bit [i,j] k)
def tell : Log → List Report
  | (q,i)::(_,j)::(_,k)::_::_::_::_::_::_::_::_::es => (role i j k).token.emit q++tell es
  | _ => []

theorem cancel (pre : Tape) (a : Bool) : bit pre (Fixed.digit (adjust pre a))=a := by
  unfold bit adjust
  cases a <;> cases mask pre <;> rfl

theorem code (a b c : Bool) :
    let i := Fixed.digit (adjust [] a)
    let j := Fixed.digit (adjust [i] b)
    let k := Fixed.digit (adjust [i,j] c)
    role i j k=decode a b c := by
  simp only [role,cancel]

theorem header (a b c : Bool) (s t u v w : Digit) (xs : Tape) (q : Bool) :
    let rs := Fold.Frame.tag a b c++[s,t,u,v,w]
    tell (log (rs++xs) q)=(decode a b c).token.emit q++tell (log xs (flow rs q)) := by
  simp only [Fold.Frame.tag,List.cons_append,List.nil_append,log,tell,code,flow]

theorem line (r : Role) (xs : Tape) (q : Bool) :
    tell (log (r.record++xs) q)=r.token.emit q++tell (log xs (flow r.record q)) := by
  cases r with
  | debit b | credit b | bias b =>
    cases b <;> exact header _ _ _ _ _ _ _ _ xs q
  | last | judge => exact header _ _ _ _ _ _ _ _ xs q

theorem trace (p : List Role) (q : Bool) :
    tell (log (deck p) q)=labels (parts p) q := by
  induction p generalizing q with
  | nil => rfl
  | cons r p ih =>
    change tell (log (r.record++deck p) q)=_
    rw [line,ih,Fold.Frame.action,utter]

theorem binary (w : Bits) :
    let x := Fold.Frame.encoder.row w
    ∃ s t es, East x (s+1) ∧ Read (movie x) s t es (tm (Watch.value w)) ∧
      Program (Fold.begin 0 (Watch.value w)) (tell es) (Fold.final (tm (Watch.value w))) := by
  obtain ⟨b,bs,e,p,v⟩ := prepare w
  dsimp only
  rw [Fold.Frame.row,Fold.Frame.seed,e,v]
  have h := Fold.Frame.supply (b::bs) (gate w)
  have a := read h
  rw [exactSize,Fold.Frame.answer _ _ p] at a
  refine ⟨_,_,_,Fold.Frame.east _ _,a,?_⟩
  rw [trace]
  have g := (ordered b bs p).program (gate w)
  rw [←(Fold.Frame.fits _).flow,Fold.Frame.answer _ _ p] at g
  rw [Part.start,show sum (sum (Watch.value bs) b) (gate w)=Watch.value (gate w::b::bs) by
    rw [Watch.value,Watch.value];unfold sum;omega] at g
  exact g

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
