import Rule30.TrackSpoolQuotientDelayPaceChargeQueue

/-!
The first mark controls a new stored delay. Suppress that single
generated bit and the same tail survives with the append slot empty.
On a nonempty tail the next bit and its operation appear on the next
ray without using the numerical decoder.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Queue
open Order (Word binary)
open LampStop.Octave.Half (parity)
open HiddenTile.Relay (put)
open Ruler (frame)

theorem tailBit (b : Bool) (w : Word) : parity (binary (b::w))=b := by
  rw [parity,Order.binary,
    show (b.toNat+2*binary w)%2=b.toNat by cases b <;> simp <;> omega]
  cases b <;> decide

theorem next (x : Row) (j : Int) (b d : Bool) (w : Word) :
    let y := load x j b (d::w)
    let r := outTime b (d::w)
    let c := CTS.next (Tag.state Dense.program Dense.start (Dense.pairs (b::d::w)))
    let k := port j
    let head := run y (r+1) (k+↑r)
    let control := run y (r+2) (k+↑r+1)
    run y (r-1) (k+↑r-1)=b ∧ head=d ∧ control=(!head) ∧
    c.tape=head::(w++(if b then [true] else [])) ∧
    (CTS.next c).tape=c.tape.drop 1++(if control then [] else [false]) := by
  have z := pulses x j (code b (d::w)).2.2.2
  rw [(stable b (d::w)).1,tailBit] at z
  dsimp only
  change run (load x j b (d::w)) (outTime b (d::w)-1) _=b ∧
    run (load x j b (d::w)) (outTime b (d::w)+1) _=d ∧
    run (load x j b (d::w)) (outTime b (d::w)+2) _=(!d) at z
  unfold outTime at z ⊢
  rw [z.1,z.2.1,z.2.2,Dense.sweep]
  cases b <;> cases d <;> simp [CTS.initial,CTS.next,Dense.program]

theorem advance (w : Word) (b : Bool) :
    headTime w+wait b=outTime b w :=
  lag _ _ _

theorem feedback (x : Row) (j : Int) (w : Word) :
    let y := load x j true w
    let t := headTime w
    let z := frame y t
    let u := put z (pin j) false
    let k := port j
    z (pin j)=true ∧ u (pin j)=false ∧ (∀i,i≠pin j → u i=z i) ∧
    Trace z k 471 true (parity (binary w)) ∧
    Trace u k 403 false (parity (binary w)) ∧
    t+471=outTime true w ∧ t+403=outTime false w ∧
    result w.length (t+471)=⟨Dense.second,w++[true]⟩ ∧
    result w.length (t+403)=⟨Dense.second,w⟩ := by
  have h := cause (v:=data true w) (q:=binary w) x j (code true w).2.2.2
  rw [(stable true w).1] at h
  obtain ⟨a,b,c,l,r,_,_,_,_⟩ := h
  dsimp only
  refine ⟨a,b,c,l.trace,r.trace,advance _ true,advance _ false,?_,?_⟩
  · rw [show headTime w+471=outTime true w from advance _ true,result,
      (kept true w).1,(kept true w).2,if_pos rfl]
  rw [show headTime w+403=outTime false w from advance _ false,result,
    (kept false w).1,(kept false w).2,if_neg (by decide),List.append_nil]

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Queue
