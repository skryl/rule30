import Rule30.QueueDialTriEncoding

/-!
All three physical sites are real Queue taps of the generated word.
The parser forces their values on every candidate row it accepts for
this launch. This makes any single-site edit there a change to the
actual representation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Vote (Bits)
open Flare.Focus.Path (live)
open Compass.Pulse (Word)
open Ruler (frame)

def shape := [1,1,4,1,1,2,1,1,1]

variable (v : Bits)

theorem advance (i : Nat) (a : live machine (tape v) (i+1)) :
    let c := clock v
    let u := Binary.elapsed machine (tape v) i
    let s := state v i
    Binary.State c s u ∧ Binary.parse c 13 (c.row u) i s.tape=true ∧
    ∃ k,0<k ∧ (∀z,Binary.Move c shape (c.row u) z ↔ z=k) ∧
      u+k=Binary.elapsed machine (tape v) (i+1) ∧
      Binary.State c (CTS.next s) (u+k) :=
  Binary.move (loaded v) rfl a

theorem moves :
    let c := clock v
    let u := duration v
    Binary.State c (state v 8) u ∧ Binary.parse c 13 (c.row u) 8 (output v)=true ∧
      c.P*u=date v ∧ run c.x (c.P*u)=stage v := by
  have h := advance v 8 (here v)
  dsimp only at h ⊢
  rw [whenRead,(generated v).2.2] at h
  have w := raw v
  exact ⟨h.1,h.2.1,w.2.2,by rw [w.2.2,w.1,arrive]⟩

def votes (c : Fast.Clock) (x : Row) := (x (c.tap 9),x (c.tap 14),x (c.tap 17))

theorem contact :
    votes (clock v) ((clock v).row (duration v))=(v.c,!v.b,!v.a) := by
  obtain ⟨a,b,c⟩ := taps v
  have h := bits v
  simp only [Prod.mk.injEq] at h
  have q := moves v
  dsimp only at q
  unfold votes Fast.Clock.row frame
  rw [q.2.2.2,q.2.2.1,a,b,c,h.1,h.2.1,h.2.2]

private theorem forced {c : Fast.Clock} {m k : Nat} {w : Word} {x y : Row}
    (p : Binary.parse c m x k w=true) (q : Binary.parse c m y k w=true)
    {j : Nat} (e : j<k+w.length+3) : x (c.tap j)=y (c.tap j) := by
  rw [Binary.parse,Fast.Clock.check,Fast.Clock.band] at p q
  have a : c.tap (Binary.bits c m k w)<c.tap j :=
    c.decreasing (by unfold Binary.bits;omega)
  have b : c.tap j≤c.d := by unfold Fast.Clock.tap;omega
  exact (p _ a b).trans (q _ a b).symm

theorem required {y : Row} (q : Binary.parse (clock v) 13 y 8 (output v)=true) :
    votes (clock v) y=(v.c,!v.b,!v.a) := by
  have p := (moves v).2.1
  rw [←contact v,votes,votes,forced q p (j:=9) (by change 9<20;decide),
    forced q p (j:=14) (by change 14<20;decide),forced q p (j:=17) (by change 17<20;decide)]

theorem launch :
    let c := clock v
    let u := Binary.elapsed machine (tape v) 8
    let y := run c.x (c.P*u)
    (state v 8).tape=output v ∧ Binary.State c (state v 8) u ∧
    Binary.parse c 13 (c.row u) 8 (output v)=true ∧
    c.tap 9+↑(c.P*u)=d+41 ∧ c.tap 14+↑(c.P*u)=d+30 ∧ c.tap 17+↑(c.P*u)=d+24 ∧
    (y (d+41),y (d+30),y (d+24))=(v.c,!v.b,!v.a) := by
  dsimp only
  rw [whenRead]
  obtain ⟨s,p,u,q⟩ := moves v
  rw [q,u]
  have r := bits v
  simp only [Prod.mk.injEq] at r
  exact ⟨(generated v).2.2,s,p,(taps v).1,(taps v).2.1,(taps v).2.2,
    by rw [r.1,r.2.1,r.2.2]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
