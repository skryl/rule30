import Rule30.TrackEchoAlias

namespace Rule30.TrackEcho
open DoubleRelay.Bobbin.Track hiding kind Kind
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.B75
open ForwardLoom.B75.Diagonal (scan stutter mode)
open TrackChime.Trio (State)
open TrackChime.Beat (Kind kind)
open TrackChime (next value adjust)
open TrackTriplet (stream arrival)
set_option Elab.async false

variable {P w : Word} {i j k d a b c n m : Nat} {H : Prop}
variable {u v : Nat → Bool} {p q : Nat → Nat}

open TrackTriplet (extra)

theorem convert (h : Latch.Emitter P w H) (a : next (stream P w) i j) :
    (tone P w i=26 → tone P w j=23 → value (extra P) (i%8) (j-i)=22) ∧
    (tone P w i=23 → tone P w j=23 → value (extra P) (i%8) (j-i)=0) ∧
    (tone P w i=23 → tone P w j=26 → value (extra P) (i%8) (j-i)=13) := by
  have := TrackTriplet.timing h (adjust w) a
  have := TrackTriplet.growing P w (adjust w) a.2.1
  have r : value (extra P) (i%8) (j-i)<35 := Nat.mod_lt _ (by decide)
  unfold tone
  omega

theorem valid (h : Latch.Emitter P w H) (z : matchWord (stream P w) (tone P w)) : H := by
  obtain ⟨i,j,k,a,b,p,q,r|⟨r,l,c,s⟩⟩ := edges z
  · have f := (convert h a).1 p q
    have g := (convert h b).2.2 q r
    obtain ⟨rfl,rfl⟩ := TrackTriplet.pair (x:=extra P) (Nat.mod_lt _ (by decide)) a b f g
    exact h.explicit.mp ⟨i,(TrackTriplet.high ..).mp a.1,
      (TrackTriplet.high ..).mp b.1,(TrackTriplet.high ..).mp b.2.2.1⟩
  exact False.elim (impossible a b c ((convert h a).1 p q) ((convert h b).2.1 q r)
    (s.imp ((convert h c).2.1 r) ((convert h c).2.2 r)))

theorem source (h : Latch.Emitter P w H) : matchWord (stream P w) (tone P w) ↔ H := by
  refine ⟨valid h,fun e=>?_⟩
  have p : adjust w%35=adjust w := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  obtain ⟨a,b,c,l,r⟩ := (TrackTriplet.alignedLock h p).mpr e
  obtain ⟨i,_,rfl⟩ := l.1.1
  obtain ⟨j,_,rfl⟩ := l.2.1
  obtain ⟨k,_,rfl⟩ := l.2.2.2.1
  have f := (TrackTriplet.heard h ..).mp l.1
  have g := (TrackTriplet.heard h ..).mp l.2
  refine ⟨k,⟨i,j,f.2.1,g.2.1,⟨f.1,r.1⟩,⟨g.1,r.2.1⟩,?_⟩,g.2.2.1,r.2.2⟩
  intro m s t v
  rcases Nat.lt_trichotomy m j with y|rfl|y
  · rw [f.2.2.2 m s y] at v;contradiction
  · exact .inr r.2.1
  rw [g.2.2.2 m y t] at v;contradiction

theorem resolve (h : Latch.Emitter P w H) {f : Nat → Nat → Prop}
    (g : Copies (stream P w) (tone P w) v phase f) :
    (∃n,scan stutter v 0 n=3) ↔ H := by
  rw [detects,←source h]
  exact ⟨g.source,g.target⟩

end Rule30.TrackEcho
