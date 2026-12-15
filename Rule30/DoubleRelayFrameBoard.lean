import Rule30.DoubleRelayFrameObserver

/-!
Both the source relation and all observed labels refer to the
same initial natural counters. The observer stops on the raw
judgment code, even when the detector stays silent forever.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Wire (At site flow)
open Fixed (Bits)
open Blocks (Program Report labels clean)

variable {bs : Bits} {b q : Bool} {m : Nat} {x : Row}

theorem content (b : Bool) (e : bs=[] ∨ Peak bs) :
    clean (parts (plan (b::bs)))=clean (Blocks.roles (Blocks.plan (b::bs) true)) :=
  (ordered b bs e).contents.trans (Blocks.ordered b bs).contents.symm

theorem answer (b q : Bool) (e : bs=[] ∨ Peak bs) :
    flow (deck (plan (b::bs))) q=tm (value (q::b::bs)) := by
  rw [(fits _).flow,content b e,←(Blocks.fits _).flow,Blocks.configured,Blocks.outcome,
    commute _ q,←Fixed.addBit]

theorem source (e : bs=[] ∨ Peak bs) (h : At m x (deck (plan (b::bs))) q) :
    Fixed.sim.Rel (begin 0 (value (q::b::bs))) x := by
  have f := fits (plan (b::bs))
  rw [(ordered b bs e).contents] at f
  have g := Fixed.start (k:=.debit 0 (value bs) b) (q:=q) (m:=m) (x:=x) ⟨_,h,f⟩
  rw [value,value,show q.toNat+2*(b.toNat+2*value bs)=sum (sum (value bs) b) q by
    unfold sum;omega]
  exact ⟨m,g⟩

theorem clocked (e : bs=[] ∨ Peak bs) (h : At m x (deck (plan (b::bs))) q) :
    ∃ rs : List Report,
      Observed x (site m (width (b::bs).length)) (count (b::bs).length) rs ∧
      Program (begin 0 (value (q::b::bs))) rs (final (tm (value (q::b::bs)))) := by
  have a := (ordered b bs e).program q
  rw [←(fits _).flow,answer _ _ e] at a
  have v := trace (noStop (b::bs)) h
  change Observed _ (site m (deck (plan (b::bs))).length) (plan (b::bs)).length _ at v
  rw [exactSize,frames] at v
  refine ⟨_,v,?_⟩
  rw [Part.start,show sum (sum (value bs) b) q=value (q::b::bs) by
    rw [value,value];unfold sum;omega] at a
  exact a

def data (bs : Bits) (q : Bool) := Wire.board (width bs.length) (deck (plan bs)) q

theorem supply (bs : Bits) (q : Bool) :
    At (width bs.length) (data bs q) (deck (plan bs)) q := Wire.loaded (exactSize bs)

theorem verdict (b q : Bool) (e : bs=[] ∨ Peak bs) :
    let n := (b::bs).length
    let x := data (b::bs) q
    let t := time n
    let r := tm (value (q::b::bs))
    Window.Report x r t ∧ Window.Rhythm x r 0 (t+1) := by
  have v := (supply (b::bs) q).report
  have h := (supply (b::bs) q).beat
  rw [answer _ _ e,exactSize] at v h
  rw [Wire.horizon,Nat.sub_self] at h
  exact ⟨v,h⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
