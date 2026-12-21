import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseStep

/-!
Combine a weighted score with a second formula of unit weight.
The alignment fee contributes a multiple of eight. Thus it changes
neither selected bit, and the unit-weight result does not affect the
release date. Clip the shifted board to zero on both exteriors.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Initial
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Positive (Pin)
variable {α : Type} {f : Bool}

def quadruple (u : Tally.Program α) : Tally.Program α :=
  u.map fun t => (t.1,4*t.2)
def program (u : Tally.Program α) (r : Formula α) := (r,1)::quadruple u
def pad (v : Tally.Program α) := (29+Tally.fee (Tally.code v))%8
def base (v : Tally.Program α) := Setup.base v (pad v)
def wall (v : Tally.Program α) := Setup.wall v (pad v)
def width (v : Tally.Program α) := wall v+562

def index (a : α → Bool) (u : Tally.Program α) (r : Formula α) :=
  base (program u r)/4+Tally.total a u

def start (a : α → Bool) (u : Tally.Program α) (r : Formula α) :=
  48*index a u r+423

def ray (u : Tally.Program α) (r : Formula α) := wall (program u r)+557

def site (a : α → Bool) (u : Tally.Program α) (r : Formula α) : Int :=
  ↑(start a u r)-↑(ray u r)

def seed (a : α → Bool) (v : Tally.Program α) (d f : Bool) :=
  Setup.seed a v (pad v) (stock d f Switch.zero)
def clip (a : α → Bool) (v : Tally.Program α) (d f : Bool) :=
  Rec.concat (steps (seed a v d f) 2) (width v) Switch.zero
def board (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool) :=
  RingScan.row (clip a (program u r) d f)

theorem score (a : α → Bool) (u : Tally.Program α) (r : Formula α) :
    Tally.total a (program u r)=4*Tally.total a u+(r.eval a).toNat := by
  have h : Tally.total a (quadruple u)=4*Tally.total a u := by
    induction u with
    | nil => rfl
    | cons t v ih =>
      rw [show quadruple (t::v)=(t.1,4*t.2)::quadruple v by rfl]
      have g : Tally.score a (t.1,4*t.2)=4*Tally.score a t := by
        unfold Tally.score
        cases t.1.eval a <;> simp
      simp only [Tally.total,List.map_cons,List.sum_cons,g,Nat.mul_add] at ih ⊢
      rw [ih]
  have g : Tally.score a (r,1)=(r.eval a).toNat := by
    unfold Tally.score
    cases r.eval a <;> simp
  rw [program,Tally.total,List.map_cons,List.sum_cons,g, Nat.add_comm]
  exact congrArg (·+(r.eval a).toNat) h

theorem align (a : α → Bool) (u : Tally.Program α) (r : Formula α) :
    base (program u r)+Tally.total a (program u r)=4*index a u r+(r.eval a).toNat ∧
    parity (index a u r)=parity (Tally.total a u) := by
  have e : base (program u r)%8=0 := by unfold base Setup.base pad;omega
  rw [score,index,parity,parity,show (base (program u r)/4+Tally.total a u)%2=
    Tally.total a u%2 by omega]
  exact ⟨by omega,rfl⟩

theorem budget (a : α → Bool) (u : Tally.Program α) (r : Formula α) :
    let v := program u r
    width v≤1890+12940*Tally.work v ∧
    start a u r≤1359+9156*Tally.work v := by
  have h := Tally.estimates (program u r)
  have l := Tally.bounded a (program u r)
  have e := (align a u r).1
  dsimp only [width,wall,Setup.wall,start]
  unfold index base Setup.base pad at *
  omega

theorem source (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool) :
    let v := program u r
    let x := seed a v d f
    let i := index a u r
    watch x (wall v+559) i (r.eval a) ∧
    OpenAt (steps x (date i)) (ray u r) (parity (Tally.total a u)) (r.eval a) d f := by
  obtain ⟨h,p,l⟩ := Setup.launch a (program u r) (pad (program u r)) (stock d f Switch.zero)
  have e : Setup.base (program u r) (pad (program u r))+Tally.total a (program u r)=
      4*index a u r+(r.eval a).toNat := (align a u r).1
  rw [e] at h p
  have y := load (by unfold Setup.wall;omega) h p l
  rw [(align a u r).2] at y
  exact y

theorem opened (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool) :
    OpenAt (steps (clip a (program u r) d f) (start a u r)) (ray u r)
      (parity (Tally.total a u)) (r.eval a) d f := by
  have h := (source a u r d f).2
  rw [show date (index a u r)=2+start a u r by unfold date start;omega,steps_add] at h
  have eq (t j : Nat) (hj : j<width (program u r)) :
      steps (clip a (program u r) d f) t j=steps (steps (seed a (program u r) d f) 2) t j :=
    Machine.Fixed.tickSame (n:=width (program u r)) (fun _ l => if_pos l) t _ hj
  have c : ray u r+4<width (program u r) := by unfold ray width;omega
  constructor
  · rw [eq _ _ (by omega),h.release]
  · rw [eq _ _ (by omega),h.strobe]
  · rw [eq _ _ (by omega),h.clear]
  · rw [eq _ _ (by omega),h.select]
  · rw [eq _ _ (by omega),h.target]
  exact (eq (start a u r+1) _ (by omega : ray u r+1<width (program u r))).trans h.rise

end Initial
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
