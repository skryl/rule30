import Rule30.BobbinLogicReturnCyclerTwinReplace

/-! Recover a complete successor frame from a single normalized
layout of positive population on both sides, given the first four
field lengths and shifts. The last field needs no guess. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Action (rep)
open Energy (mass)
open Calls.Ages
set_option Elab.async false

def remainder (z : State) (w : Tape) : State :=
  let p := send 0 w
  ⟨z.write-p.write, Normal.move (0-p.write) (z.ones.drop p.ones.length)⟩

theorem after {l a : Tape} (e : Fold.Same l a) (w : Tape) :
    remainder (send 0 (a++w)) l=send 0 w := by
  unfold remainder
  rw [e,send.append]
  dsimp only [pre]
  rw [List.drop_left,Fold.translate (send 0 a).write w]
  dsimp only
  rw [(show ∀p q : Digit,p+q-p=q by decide),
    Fold.opposite _ _ ((show ∀p : Digit,(0-p)+p=0 by decide) _)]
  rfl

def piece (z : State) (l : Tape) (n : Nat) (q : Digit) :=
  Fold.spell q ((remainder z l).ones.take n)

def ending (z : State) (l : Tape) :=
  let t := remainder z l
  Fold.spell t.write t.ones

theorem pieceAt {l a : Tape} (e : Fold.Same l a) (w y : Tape) :
    piece (send 0 (a++(w++y))) l (mass w) (send 0 w).write = canonical w := by
  rw [piece,after e,send.append]
  change Fold.spell _ (((send 0 w).ones++_).take (mass w))=_
  have g : (send 0 w).ones.length=mass w := mass.length w 0
  rw [←g,List.take_left]
  rfl

theorem endingAt {l a : Tape} (e : Fold.Same l a) (w : Tape) :
    ending (send 0 (a++w)) l = canonical w := by
  rw [ending,after e]
  rfl

def recover (z : State) (n m a u b v : Nat) (p q r s : Digit) : Frame :=
  let f := piece z [] a p
  let x := piece z f u q
  let west := f++rep x n
  let c := piece z west b r
  let y := piece z (west++c) v s
  ⟨f,x,c,y,ending z (west++c++rep y m)⟩

theorem reconstruct (f : Frame) (n m : Nat) :
    recover (send 0 (word f (n+1) (m+1))) (n+1) (m+1)
      (mass f.front) (mass f.west) (mass f.middle) (mass f.east)
      (send 0 f.front).write (send 0 f.west).write
      (send 0 f.middle).write (send 0 f.east).write = normalize f := by
  let z := send 0 (word f (n+1) (m+1))
  have a : piece z [] (mass f.front) (send 0 f.front).write=canonical f.front := by
    simpa only [z,word,List.append_assoc,List.nil_append] using
      pieceAt (Fold.Same.refl []) f.front
        (rep f.west (n+1)++f.middle++rep f.east (m+1)++f.last)
  have i := canonicalSame f.front
  have u : piece z (canonical f.front) (mass f.west) (send 0 f.west).write=canonical f.west := by
    simpa only [z,word,List.append_assoc,rep] using
      pieceAt i f.west (rep f.west n++f.middle++rep f.east (m+1)++f.last)
  let w := canonical f.front++rep (canonical f.west) (n+1)
  have j := i.join (repeatSame (canonicalSame f.west) (n+1))
  have b : piece z w (mass f.middle) (send 0 f.middle).write=canonical f.middle := by
    simpa only [z,w,word,List.append_assoc] using
      pieceAt j f.middle (rep f.east (m+1)++f.last)
  have k := j.join (canonicalSame f.middle)
  have v : piece z (w++canonical f.middle) (mass f.east) (send 0 f.east).write
      =canonical f.east := by
    simpa only [z,w,word,List.append_assoc,rep] using
      pieceAt k f.east (rep f.east m++f.last)
  have c := endingAt (k.join (repeatSame (canonicalSame f.east) (m+1))) f.last
  unfold recover
  dsimp only
  rw [a,u,b,v,word,c]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
