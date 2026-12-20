import Rule30.LampStopSpoolGate

/-!
An obstruction to reusing the western preparation. With this contact
pattern and dummy lane, one initial site already carries parity, even
if the preparer never requested the final answer. This is forced for
*every* initialization preserving the upper rays and the same receiver
plate at the selected age. The argument does not assume inverse fitting.
-/
namespace Rule30.LampStop.Spool
open TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound hiding time lower
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {r d : Nat} {bs : Word}

/-- Preserve the data and place just the thirty-two specified receiver
bits at the inspection tick. No assumption on the other western cells. -/
def Compatible (x : Row) (r d : Nat) (bs : Word) :=
  (∀i,ray (time d)≤i → x i=template r d bs i) ∧
  Has (run x (time d)) (Shell.base (time d) 0+1) 32 Shell.plate

theorem fits (r d : Nat) (bs : Word) : Compatible (board r d bs) r d bs :=
  ⟨fun _ v => above _ _ v,(waiting _ _).2⟩

def postword (p : Bool) : Nat := if p then 0xd374dd else 0x2388e2
def digest (p : Bool) := evolve (join 1 32 Shell.plate (postword p)) 12

private theorem table (p : Bool) : ∀j : Fin 24,
    (localWord p true)[34-j.val]?=some ((postword p).testBit j.val) := by
  cases p <;> decide +kernel

theorem Compatible.pattern (h : Compatible x r d bs) (l : order r bs≤d) :
    Has (run x (time d)) (mouth (time d)) 24 (postword (even bs)) := by
  intro i u
  let z := edge r d bs-↑(pitch r*bs.length)
  have q := look (template r d bs) (time d) (start z r) 35 (34-i) (by omega)
  rw [(parts (finalLane r d bs l)).1,table _ ⟨i,u⟩] at q
  have e : start z r-34=ray (time d) := tap _ _ _
  rw [TrackSpool.Window.downstream (s:=ray (time d)-1)
    (fun j a => h.1 j (by omega)) _ _ (by unfold ray;omega)]
  rw [raw,show start z r-↑(34-i:Nat)+↑(time d)=mouth (time d)+↑i by unfold ray at e;omega] at q
  exact Option.some.inj q

/-- Offsets are counted west of the tap's initial ray. For every
offset covered by the chosen return, this entire calculation is
forced by the contact, even with an arbitrary remote west. -/
theorem Compatible.recalled (h : Compatible x r d bs) (l : order r bs≤d)
    (j : Nat) (a : j<32) (u : edge r d bs-(ray (time d)-32+↑j)<↑d) :
    x (ray (time d)-32+↑j)=(digest (even bs)).testBit j := by
  have q := h.pattern l
  rw [show mouth (time d)=Shell.base (time d) 0+1+↑(32:Nat) by unfold mouth;omega] at q
  have p := (((h.2.append q).after (m:=32) 12 (by decide)) j a).symm
  have g : TrackSpool.Front.East x (edge r d bs) := by
    intro i hi
    rw [h.1 i (by unfold edge at hi;omega)]
    exact (original r d bs).1 i hi
  have v := later d
  rw [←run_add,later,show Shell.base (time d) 0+1+↑(12:Nat)+↑j=
      edge r d bs+↑(30*2^d:Nat)-(edge r d bs-(ray (time d)-32+↑j))
      by unfold ray mouth;omega,TrackSpool.Front.returns g _ _ u,
      show edge r d bs-(edge r d bs-(ray (time d)-32+↑j))=ray (time d)-32+↑j by omega] at p
  exact p

theorem Compatible.exposed (h : Compatible x r d bs) (l : order r bs≤d) (m : 1≤r) :
    x (ray (time d)-4)=even bs := by
  have e := h.recalled l 28 (by decide) (by
    rw [order,Nat.mul_succ] at l
    unfold edge jump pitch at *
    omega)
  rw [show ray (time d)-32+↑(28:Nat)=ray (time d)-4 by omega] at e
  exact e.trans (by cases even bs <;> decide +kernel)

theorem initialParity (r d : Nat) (bs : Word) (l : order r bs≤d) (m : 1≤r) :
    board r d bs (ray (time d)-4)=even bs := (fits r d bs).exposed l m

theorem separate {y : Row} {cs : Word} (h : Compatible x r d bs)
    (k : Compatible y r d cs) (l : order r bs≤d) (u : order r cs≤d) (m : 1≤r)
    (a : even bs≠even cs) : ¬∀i<ray (time d),x i=y i := by
  intro g
  have p := g (ray (time d)-4) (by omega)
  rw [h.exposed l m,k.exposed u m] at p
  exact a p

end Rule30.LampStop.Spool
