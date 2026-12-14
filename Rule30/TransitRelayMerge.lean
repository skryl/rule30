import Rule30.TransitRelayPanel

/-!
Five cells identify the installed gate. The three data cells are
free, with identical program and spacer cells for every assignment.
All sixteen entry patterns occur in order before each common output.
When a later entry is reached, the operands are still literal and the
target has accumulated the XOR of the two truth tables.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)

def tag (x : Row) : Gate :=
  match (x 5).toNat+2*(x 6).toNat+4*(x 7).toNat+8*(x 8).toNat+16*(x 9).toNat with
  | 22 => 0
  | 24 => 1
  | 19 => 2
  | 6 => 3
  | 1 => 4
  | 9 => 5
  | 20 => 6
  | 0 => 7
  | 17 => 8
  | 15 => 9
  | 2 => 10
  | 13 => 11
  | 7 => 12
  | 8 => 13
  | 18 => 14
  | _ => 15

variable {g h : Gate} {x y : Row} {d e : Bits}

theorem Ready.tag (r : Ready x g d) : Relay.tag x=g := by
  rw [Relay.tag,Panel.cell r 5 (by decide),Panel.cell r 6 (by decide),
    Panel.cell r 7 (by decide),Panel.cell r 8 (by decide),Panel.cell r 9 (by decide)]
  clear r
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

theorem Ready.fixed (r : Ready x g d) (j : Int) (lo : 0≤j)
    (aux : j≠0 ∧ j≠1 ∧ j≠3) : x j=(entry g).2.testBit j.toNat := by
  rw [Panel.cell r _ lo]
  have w : (program g d).testBit 2=(entry g).2.testBit 2 ∧
      program g d >>> 4=(entry g).2 >>> 4 := by
    clear r
    obtain ⟨u,v,t⟩ := d
    decide +revert +kernel
  by_cases eq : j=2
  · rw [eq];exact w.1
  have h := congrArg (fun z => Nat.testBit z (j.toNat-4)) w.2
  simp only [Nat.testBit_shiftRight,show 4+(j.toNat-4)=j.toNat by omega] at h
  exact h

theorem Ready.independent (r : Ready x g d) (s : Ready y g e) (j : Int) (lo : 0≤j)
    (aux : j≠0 ∧ j≠1 ∧ j≠3) : x j=y j :=
  (r.fixed j lo aux).trans (s.fixed j lo aux).symm

theorem Ready.compute (r : Ready x g d) :
    inputs (frame x (delay g))=d.mix g ∧
    frame x (delay g) 0=(x 0 ^^ eval g (x 3) (x 1)) := by
  refine ⟨r.merge.read,?_⟩
  have u := congrArg Bits.u r.read
  have v := congrArg Bits.v r.read
  have t := congrArg Bits.t r.read
  have b := congrArg Bits.t r.merge.read
  simp only [inputs,Bits.mix] at u v t b
  rw [u,v,t,b]

/-- A whole 256-tick return can be split at any other entry
that precedes the same merge. -/
theorem Ready.into (r : Ready x g d) (le : delay h≤delay g) :
    Ready (frame x (delay g-delay h)) h ((d.mix g).mix h) := by
  apply Ready.of_merge
  · rw [Bits.cancel,← Ruler.add,Nat.sub_add_cancel le]
    exact r.merge
  exact West.blank (b:=22) r.tail _

theorem Merged.back (m : Merged x d) (g : Gate) :
    Ready (frame x (256-delay g)) g (d.turn.mix g) := by
  have le := delay.bound g
  apply Ready.of_merge
  · rw [Bits.cancel,← Ruler.add,Nat.sub_add_cancel (by omega)]
    exact m.next
  have endWord : common d<2^23 := by
    clear m
    obtain ⟨u,v,t⟩ := d
    decide +revert +kernel
  exact West.blank (b:=22) (Panel.top m endWord) _

theorem Merged.write (m : Merged x d) :
    frame x 1 (-1)=(x (-1) ^^ (d.t || d.v)) := by
  have a := congrArg Bits.t m.read
  have b := congrArg Bits.v m.read
  change localRule (x (-1)) (x 0) (x 1)=_
  change x 0=d.t at a
  change x 1=d.v at b
  rw [localRule,a,b]

end Rule30.Transit.Relay
