import Rule30.DrumPitchLogicNineLine
import Rule30.PentaTollSwiftLineQueue

/-! The physical lamp stream implements the three outgoing bits with
the sender's routing digit already encoded in their positions. The
return line copies all nine samples without inspecting any label. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
open Penta.Toll
open Penta.Toll.Swift.Nine (Code)
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 4000000

variable {α : Type}

abbrev Header (α : Type) := α → Mode × Bool

def program (c : Code α) (g : Header α) : Plan := fun j =>
  let h := g (c.address j)
  ⟨h.1,h.2,⟨c.tritAt j,c.tritBound j⟩⟩

theorem cycle (c : Code α) (g : Header α) (j : Nat) :
    program c g (j+c.period)=program c g j := by
  have a := c.sameAddress j 1
  have b := c.sameTrit j 1
  rw [Nat.mul_one] at a b
  simp only [program,a,b]

def incoming (f : Stream) (j : Nat) := (f j).2

def tap (c : Code α) (f : Stream) (k : Nat) :=
  data f (k/3) (3*(k%3)+c.tritAt (k/3))

def Runs (c : Code α) (g : Header α) (w : List α) (f : Stream) :=
  Line (program c g) c.period (c.seedBit w) f

def compute (c : Code α) (g : Header α) (w : List α) :=
  play (program c g) c.period c.pos (c.seedBit w)

theorem runs (c : Code α) (g : Header α) (w : List α) :
    Runs c g w (compute c g w) := actual _ _ _ _

variable {c : Code α} {g : Header α} {w : List α} {f : Stream}

theorem Runs.bit (h : Runs c g w f) (j i : Nat) (l : i<3) :
    tap c f (3*j+i)=send (g (c.address j)).1 (Duplex.mk (incoming f j) (phase (program c g) f j)) i := by
  have b := c.tritBound j
  rw [tap,show (3*j+i)/3=j by omega,show (3*j+i)%3=i by omega]
  rw [(Line.lamps h j _ (by omega)).1,output]
  change (decide _ && _)=_
  rw [show (3*i+c.tritAt j)%3=c.tritAt j by omega,
    show (3*i+c.tritAt j)/3=i by omega]
  simp only [program,decide_true,Bool.true_and,incoming]

theorem Runs.active (h : Runs c g w f) (k : Nat) :
    tap c f k=true → incoming f (k/3)=true := by
  have a := h.bit (k/3) (k%3) (by omega)
  rw [show 3*(k/3)+k%3=k by omega] at a
  rw [a,send,(by decide : ∀b q,front (Duplex.mk b q)=b)]
  exact fun z => ((Bool.and_eq_true _ _).mp z).1

theorem Runs.line (h : Runs c g w f) : c.Line w (incoming f) (tap c f) := by
  constructor
  intro i
  rw [incoming,Line.receive h,c.seedBit_iff]
  apply or_congr_right
  constructor
  · rintro ⟨j,k,l,hk,e⟩
    have a := hk
    rw [(Line.lamps h j k l).1,output] at a
    have t : k%3=c.tritAt j := eq_of_beq ((Bool.and_eq_true _ _).mp a).1
    have b : (3*j+k/3)/3=j := by omega
    refine ⟨3*j+k/3,?_,?_⟩
    · rw [tap,b,show 3*((3*j+k/3)%3)+c.tritAt j=k by omega]
      exact hk
    rw [Code.route,Nat.mul_one,b]
    omega
  rintro ⟨k,a,e⟩
  have b := c.tritBound (k/3)
  refine ⟨k/3,3*(k%3)+c.tritAt (k/3),by omega,a,?_⟩
  rw [Code.route,Nat.mul_one] at e
  omega

theorem Runs.fifo (h : Runs c g w f) (k : Nat) :
    Eye.record c.address (incoming f) 0 (c.period+3*max (3*(c.period*w.length)) k)=
      w++Eye.record c.target (tap c f) 0 k :=
  h.line.fifo h.active k

theorem Runs.returned (h : Runs c g w f) (j k : Nat)
    (l : k<9) (b : 2*(c.period*w.length)≤c.period+9*j+k) :
    incoming f (c.period+9*j+k)=data f j k := by
  apply Bool.eq_iff_iff.mpr
  rw [incoming,Line.receive h,c.seedBit_iff]
  constructor
  · rintro (s|⟨m,n,a,r,e⟩)
    · have := s.bounds; omega
    rw [show m=j by omega,show n=k by omega] at r
    exact r
  intro a
  exact .inr ⟨j,k,l,a,rfl⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
