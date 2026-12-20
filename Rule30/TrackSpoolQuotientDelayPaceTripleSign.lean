import Rule30.TrackSpoolQuotientDelayPaceTripleBoard

/-!
Locate three successive writes with fixed tests on the orbit.
The first test sees the OR of adjacent sites on ten consecutive
rows. The second sees two sites at one instant. The third sees
three sites spread over four ticks. No test takes the word, its
length, or a table of reference phases as input.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Triple
open LampStop.Octave.Half.Band (Idle)
open Order (Word binary)
open Charge.Queue (baseTime)
open Ruler (frame)
set_option maxHeartbeats 96000000
set_option maxRecDepth 16000
set_option Elab.async false

def pattern (b : Bool) := if b then 0x3f else 0x3e2
def pair (y : Row) (k : Int) := y k || y (k+1)
def Seen (x : Row) (k : Int) (t : Nat) (b : Bool) :=
  9≤t ∧ ∀i : Fin 10,pair (frame x (t-9+i.val)) k=(pattern b).testBit i.val
def Mark (x : Row) (k : Int) (t : Nat) := ∃b,Seen x k t b
def Hit (x : Row) (k : Int) (t : Nat) :=
  Mark x k t ∧ ∀i,i<t → ¬Mark x k i

theorem absent : ∀p : Fin 1088,∀b : Bool,
    ¬∀i : Fin 10,(edge (p.val+i.val)).testBit 1=(pattern b).testBit i.val := by
  decide +kernel

theorem active : ∀b d e f : Bool,
    ((window b d e f).testBit 5 || (window b d e f).testBit 6)=(pattern b).testBit 9 ∧
    (window b d e f).testBit 6=(!b) ∧
    ∀i : Fin 9,(edge (wait b-9+i.val)).testBit 1=(pattern b).testBit i.val := by
  decide +kernel

variable {x : Row} {j : Int} {A t r s u v w : Nat}

theorem quiet (h : Idle (drive A) x j t) (l : r<t) : ¬Mark x j r := by
  rintro ⟨b,m,a⟩
  apply absent ⟨(offset A+(r-9))%1088,by omega⟩ b
  intro i
  dsimp only
  have e := a i
  rw [pair,Charge.pairBit (h _ (by omega)),drive,
    show edge (offset A+(r-9+i.val))=edge ((offset A+(r-9))%1088+i.val) by
      rw [edge,edge,show (offset A+(r-9+i.val))%1088=
        ((offset A+(r-9))%1088+i.val)%1088 by omega]] at e
  exact e

theorem detect (x : Row) (j : Int) (b d e : Bool) (w : Word) :
    let v := d::e::w
    let y := load x j b v
    let r := start b v
    Hit y (core j) r ∧ Seen y (core j) r b ∧ frame y r (core j+1)=(!b) := by
  obtain ⟨_,⟨h,_⟩,a⟩ := contact x j b d e w
  let v := d::e::w
  let y := load x j b v
  let r := start b v
  have c := a 5 (by decide)
  have g := a 6 (by decide)
  rw [show port j+↑(5:Nat)=core j by unfold port;omega] at c
  rw [show port j+↑(6:Nat)=core j+1 by unfold port;omega] at g
  obtain ⟨k,f,u⟩ := active b d e (LampStop.Octave.Half.parity (binary w))
  have l : 9≤wait b := by cases b <;> decide
  have p : Seen y (core j) r b := by
    have m : 9≤r := by unfold r start;omega
    refine ⟨m,?_⟩
    intro i
    by_cases z : i.val<9
    · change pair (frame (load x j b v) (start b v-9+i.val)) (core j)=_
      rw [pair,Charge.pairBit (h _ (by unfold v start;omega)),
        start,show shot v+wait b-9+i.val=shot v+(wait b-9+i.val) by omega,shot,aligned]
      exact u ⟨i.val,z⟩
    rw [show i.val=9 by omega,show r-9+9=r by omega,pair]
    unfold y r v
    rw [c,g]
    exact k
  exact ⟨⟨⟨b,p⟩,fun _ l => quiet h l⟩,p,g.trans f⟩

theorem Hit.unique (a : Hit x j t) (b : Hit x j r) : t=r := by
  have l : ¬t<r := fun g => b.2 t g a.1
  have y : ¬r<t := fun g => a.2 r g b.1
  omega

def Follow (y : Row) (j : Int) (r s t : Nat) :=
  Hit y (core j) r ∧ r≤s ∧
  First (fun i => second (frame (frame y r) i) (port j)) (s-r) ∧
  s+6≤t ∧ First (fun i => third (frame (frame y (s+2)) i)
    (frame (frame y (s+2)) (i+4)) (port j)) (t-(s+6))

theorem Follow.unique {q : Nat} (a : Follow x j r s t) (b : Follow x j u v q) :
    r=u ∧ s=v ∧ t=q := by
  have z := a.1.unique b.1
  subst u
  have l := a.2.2.1.unique b.2.2.1
  have h : s=v := by have := a.2.1;have := b.2.1;omega
  subst v
  have e := a.2.2.2.2.unique b.2.2.2.2
  have := a.2.2.2.1
  have := b.2.2.2.1
  exact ⟨rfl,rfl,by omega⟩

def time (b d e g : Bool) (w : Word) :=
  start b (d::e::w)+arm d+(span g+4)

theorem follow (x : Row) (j : Int) (b d e : Bool) (w : Word) :
    let y := load x j b (d::e::w)
    let r := start b (d::e::w)
    Follow y j r (r+pause d) (time b d e e w) := by
  obtain ⟨_,_,c,_,_,l,_⟩ := live x j b d e w
  dsimp only
  refine ⟨(detect x j b d e w).1,by omega,?_,by unfold time arm;omega,?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact c
  rw [Nat.add_assoc _ (pause d) 2,show time b d e e w-(start b (d::e::w)+pause d+6)
    =span e by unfold time arm;omega]
  exact l.1

end Rule30.TrackSpool.Quotient.Delay.Pace.Triple
