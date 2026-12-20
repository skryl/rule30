import Rule30.TrackSpoolSpindleWatchFourForever

/-!
A single fixed periodic background transports all four packet
states. Nine ticks shift the carrier sixteen sites in the frame.
Every temporal phase contains a synchronizing 010 for rewinding.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail
open Ruler (frame)
open HiddenTile (Strip)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 46000
set_option maxHeartbeats 56000000
set_option Elab.async false

def carrier : Nat :=
  0x38e3a8bfcdb6604c860208237490a285fb0f803f7dc476f5d7a4c097fc99107989a695b00e92761ef960
def phase (p : Nat) := advance (carrier+2^334*carrier) p%2^334
def line (p : Nat) (i : Int) := (phase p).testBit (i%334).toNat
def base (j : Int) : Row := fun i => line 0 (i-j)
def pin (p : Nat) := ([7,15,9,2,6,11,7,11,3] : List Nat)[p]?.getD 0
def square (q : State) := state (snd q) (fst q)
def plate : StripPlan.Part := ⟨16,9,0xe38e,by decide,by decide⟩
def Active (x : Row) (j : Int) (q : State) := Port x j q ∧ ∀i,i<j → x i=base j i

theorem facts :
    (∀q : State,∀u : Fin 4,advance (2^16*(4096*u.val+word q)+plate.code) 9%4096=
      word (square q)) ∧ (∀q : State,square (square q)=q) ∧
    (∀r : Fin 16,(phase 0).testBit (318+r.val)=plate.code.testBit r.val) ∧
    (∀r : Fin 2,(phase 0).testBit r.val=false) ∧
    (∀p : Fin 9,let i:=pin p.val
      i<16 ∧ (phase p.val).testBit i=false ∧ (phase p.val).testBit (i+1)=true ∧
      (phase p.val).testBit (i+2)=false) := by
  decide +kernel

theorem shift : ∀i : Fin 334,
    (phase 9).testBit i.val=(phase 0).testBit ((i.val+16)%334) := by
  decide +kernel

theorem localStep : ∀p : Fin 9,∀i : Fin 334,
    (phase (p.val+1)).testBit i.val=
      ((phase p.val).testBit i.val ^^
        ((phase p.val).testBit ((i.val+1)%334) || (phase p.val).testBit ((i.val+2)%334))) := by
  decide +kernel

theorem single (x : Row) (i : Int) : frame x 1 i=(x i ^^ (x (i+1) || x (i+2))) := by
  rw [frame,run,run,Rule30.step,localRule,Int.natCast_one,Int.add_sub_cancel,show i+1+1=i+2 by omega]

theorem move (j : Int) (p : Nat) (l : p≤9) :
    frame (base j) p=fun i => line p (i-j) := by
  induction p with
  | zero => rw [Ruler.origin];rfl
  | succ p ih =>
    rw [Ruler.add,ih (by omega)]
    funext i
    rw [single]
    change (line p (i-j) ^^ (line p (i+1-j) || line p (i+2-j)))=line (p+1) (i-j)
    unfold line
    have a := (localStep ⟨p,by omega⟩ ⟨((i-j)%334).toNat,by omega⟩).symm
    dsimp only at a
    rwa [show (((i-j)%334).toNat+1)%334=((i+1-j)%334).toNat by omega,
      show (((i-j)%334).toNat+2)%334=((i+2-j)%334).toNat by omega] at a

theorem again (j : Int) : frame (base j) 9=base (j-16) := by
  rw [move _ _ (by decide)]
  funext i
  change (phase 9).testBit ((i-j)%334).toNat=(phase 0).testBit ((i-(j-16))%334).toNat
  rw [show ((i-(j-16))%334).toNat=(((i-j)%334).toNat+16)%334 by omega]
  exact shift ⟨((i-j)%334).toNat,by omega⟩

end Rule30.TrackSpool.Spindle.Watch.Four.Rail
