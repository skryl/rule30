import Rule30.TrackSpoolDuoPathMarkSections

/-! Exact whole-strip response. Even the edited slot reads a
complete, uncorrupted mask. The only difference in the local scans
is a single high-bit inversion between that slot and the next. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q code Live)
set_option Elab.async false
set_option maxHeartbeats 350000

variable {α : Type} (u : Sym α → Action) (f : Table α)
    (l : List (Sym α)) (t : Sym α) (v : List (Sym α))

theorem join (d : Q) :
    output u f d (l++t::v)=
      output u f d l ++ (f (scan u d l) t ++ output u f (advance (u t) (scan u d l)) v) := by
  induction l generalizing d with
  | nil => rw [List.nil_append,scan,output,output,List.nil_append]
  | cons b l ih => rw [List.cons_append,output,output,ih,scan,List.append_assoc]

def changed := output u f zero (l++[t]) ++
  output u f (Pair.changed (scan u zero (l++[t]))) v

variable {n : Nat} {p : Program (Fin n)} {q : Fin n}
    {g : Bool} {x : Row} {z : Int}

theorem whole (l : Tape n) (t : Sym (Cell n)) (v : Tape n)
    (a : Ready p q x z ((l++[t])++v)) (h : kept (gateAt p q g) zero l t=true)
    {f : Table (Cell n)} (b : Fits f (radius p q)) :
    let A := Twin.symbols n
    let r := radius p q
    let w := (l++[t])++v
    let m := w.length
    let j := date p q m 2
    let s := atStrip p q g z m
    let y := Hit.trial p q g w x z (index A r l.length)
    display A r y j s f m=changed (gateAt p q g) f l t v := by
  let A := Twin.symbols n
  let r := radius p q
  let w := (l++[t])++v
  let m := w.length
  let j := date p q m 2
  let s := atStrip p q g z m
  let y := Hit.trial p q g w x z (index A r l.length)
  let u := gateAt p q g
  have r₁ : Slice y j s zero (strip A r u l ++ Slice.paints A r t) := preceding a g
  have k := Slice.jump r₁ (carryOut A r u zero l)
  rw [total] at k
  have first : display A r y j s f (l++[t]).length=output u f zero (l++[t]) := by
    have e := Slice.complete (Slice.head r₁) b
    have d := Slice.decoded k b
    rw [List.length_append,divide,join,output,List.append_nil]
    rw [List.length_singleton,display,display,List.append_nil]
    exact congr (congrArg HAppend.hAppend e) d
  have r₂ := posterior a (singleton A r u zero l t h) (shortIndex A r u l t [])
  have last := Slice.complete (v:=v) (a:=A) (u:=u) r₂ b
  change display A r y j s f ((l++[t])++v).length=_
  rw [List.length_append,divide,first,changed]
  exact congrArg (output u f zero (l++[t]) ++ ·) last

end Rule30.TrackSpool.Duo.Twins.Path.Mark
