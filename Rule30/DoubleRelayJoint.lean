import Rule30.DoubleRelayOrbitResult

/-!
A common two-tick controlled-controlled-XOR at both possible alignments
of a pulse and a tap. The pulse chooses whether a physical A can
control a write on its neighboring B. In the delayed alignment the
input A is exactly the newly written A of the signed output.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint
open Ruler Packet Plan.Packed

def guard (u : Row) := u 1
def enable (u : Row) := u 2 || u 3
def target (u : Row) := B (frame u 2)
def change (u : Row) := B u ^^ target u
def invert (u : Row) := Recurrent.toggle u 0
def input (x : Row) (d : Bool) := if d then frame x 2 else x
def active (x : Row) (d : Bool) := change (input x d)

variable {u x : Row} {d q : Bool}

theorem toffoli (h : guard u=true) :
    target u=(B u ^^ (A u && enable u)) := by
  have t : target u=localRule (localRule (u (-1)) (u 0) (u 1))
    (localRule (u 0) (u 1) (u 2)) (localRule (u 1) (u 2) (u 3)) := rfl
  rw [t,A,B,enable,show u 1=true from h]
  cases u (-1) <;> cases u 0 <;> cases u 2 <;> cases u 3 <;> rfl

theorem toggle (h : guard u=true) : change u=(A u && enable u) := by
  rw [change,toffoli h];cases B u <;> cases A u <;> cases enable u <;> rfl

theorem invertAct (h : guard u=true) :
    B (invert u)=B u ∧ target (invert u)=(target u ^^ enable u) := by
  have g : guard (invert u)=true := h
  have a : A (invert u)=(!A u) := rfl
  have b : B (invert u)=B u := rfl
  have r : enable (invert u)=enable u := rfl
  rw [toffoli h,toffoli g,b,a,r]
  cases A u <;> cases B u <;> cases enable u <;> decide

private theorem table (q a b : Bool) (v : Fin 4) :
    let initial := join 1 2 (b.toNat+2*a.toNat) (join 1 5 (packLead q) v.val)
    let z := evolve initial 2
    z.testBit 2=true ∧ (z.testBit 3 || z.testBit 4)=q ∧
    z.testBit 1=(a ^^ q) ∧ z.testBit 0=(b ^^ a) := by
  decide +revert +kernel

private theorem held (h : Gate x true q) :
    guard (frame x 2)=true ∧ enable (frame x 2)=q ∧
    A (frame x 2)=(A x ^^ q) ∧ B (frame x 2)=(B x ^^ A x) := by
  have t : Has x (-1) 2 ((B x).toNat+2*(A x).toNat) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · change _=B x
      cases A x <;> cases B x <;> rfl
    change _=A x
    cases A x <;> cases B x <;> rfl
  let v : Fin 4 := ⟨pack (fun i => x (6+i)) 2,pack_lt _ _⟩
  have more : Has x 6 2 v.val := by intro i hi;simp [v,pack_bit,hi]
  have low : Has x (-1) 9
      (join 1 2 ((B x).toNat+2*(A x).toNat) (join 1 5 (packLead q) v.val)) :=
    t.append (Has.append h more)
  have s := low.after (m:=5) 2 (by decide)
  have w := table q (A x) (B x) v
  dsimp only at w
  rw [s 2 (by decide),s 1 (by decide),s 0 (by decide),s 3 (by decide),s 4 (by decide)] at w
  exact w

theorem gate (h : Gate x d q) :
    guard (input x d)=true ∧ enable (input x d)=q ∧
    A (input x d)=(if d then A (output x d) else A x) ∧
    B (input x d)=(B x ^^ (d && A x)) := by
  cases d
  · have p := (h 0 (by decide)).symm
    have s := (h 1 (by decide)).symm
    have t := h.input
    have u : guard x=true := p.trans (by cases q <;> rfl)
    have r : x 2=false := s.trans (by cases q <;> rfl)
    have w : x 3=q := t
    exact ⟨u,by change (x 2 || x 3)=q;rw [r,w];rfl,rfl,by simp [input]⟩
  obtain ⟨p,s,_,t⟩ := held h
  exact ⟨p,s,rfl,by simpa [input] using t⟩

theorem action (h : Gate x d q) :
    active x d=(q && (A x ^^ d)) := by
  obtain ⟨g,e,v,_⟩ := gate h
  rw [active,toggle g,e,v,h.act.1]
  cases d <;> cases q <;> cases A x <;> rfl

theorem signal (h : Gate x d q) :
    B (input (flip x d) d)=B (input x d) ∧
    (active (flip x d) d ^^ active x d)=(A x ^^ d) := by
  have a : A (flip x d)=A x := by
    rw [A,flip,Recurrent.toggle,if_neg (by unfold port;omega)];rfl
  have b : B (flip x d)=B x := by
    rw [B,flip,Recurrent.toggle,if_neg (by unfold port;omega)];rfl
  rw [(gate h.flipped).2.2.2,(gate h).2.2.2,action h.flipped,action h,a,b]
  cases d <;> cases q <;> cases A x <;> cases B x <;> decide

end Rule30.Two.SignedRelay.Restore.Orbit.Joint
