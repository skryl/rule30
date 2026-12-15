import Rule30.CompassBellApertureSevenSoundPortLogicGate

/-! At every launch through emptiness on a halting input,
the actual tap equals the head bit while occupied and p when
empty. Flipping it precludes every simultaneous parse. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
open Rotor.Front.Pair.Compass
open Queue Tower.Sentry
open BinaryCut (Check Rejected)
open Watched.Control.Motion.Vault (Ray.walk)

/-- Moving coordinates, expressed as offsets from ray one. -/
def offset (p : Bool) (k : Nat) : Nat :=
  match p,k with
  | true,0 => 40
  | true,1 => 38
  | true,_ => 37
  | false,0 => 39
  | false,1 => 37
  | false,2 => 36
  | false,3 => 34
  | false,_ => 31

/-- The comparison age and the gap in which the two upper rays
first disagree. Offsets high, point and low are zero-based. -/
private def gap (p a b : Bool) (k : Nat) : BinaryCut.Gap :=
  match p,a,b,k with
  | false,false,_,0 => ⟨4,10,34,32,30⟩
  | false,false,_,1 => ⟨3,15,36,35,34⟩
  | false,false,_,_ => ⟨3,17,36,35,34⟩
  | false,true,false,0 => ⟨4,22,34,32,29⟩
  | false,true,false,1 => ⟨3,21,36,35,34⟩
  | false,true,false,2 => ⟨3,23,36,35,34⟩
  | false,true,false,_ => ⟨4,43,34,33,29⟩
  | false,true,true,0 => ⟨3,14,36,35,34⟩
  | false,true,true,1 => ⟨3,13,36,35,34⟩
  | false,true,true,2 => ⟨3,51,36,35,34⟩
  | false,true,true,3 => ⟨4,71,34,33,31⟩
  | false,true,true,_ => ⟨9,1055,24,23,22⟩
  | true,_,_,0 => ⟨1,2,40,39,38⟩
  | true,_,_,1 => ⟨3,7,37,36,35⟩
  | true,_,_,_ => ⟨4,17,35,34,32⟩

def site (p a b : Bool) (k : Nat) : Int := 1+↑(offset p k)+↑(time p a b k)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option Elab.async false

private theorem checked :
    ∀p a b,accepts p a b=true → ∀j : Fin (index a b+1),
      let k := j.val
      let t := time p a b k
      Check (payload p a b) 2 (Binary.age 0 (tape a b)) 6 k t (offset p k) (gap p a b k) ∧
      (Ray.walk (payload p a b) t).testBit (offset p k)=(source p a b k).tape.headD p ∧
      t<signal p a b := by decide +kernel

variable (p a b : Bool)

theorem exposed (e : accepts p a b=true) {k : Nat} (l : k≤index a b) :
    let c := clock p a b
    let t := time p a b k
    c.tap (k+1)+↑t=site p a b k ∧
    run c.x t (site p a b k)=(source p a b k).tape.headD p ∧
    Rejected c 6 t k ∧ t<signal p a b := by
  intro c t
  obtain ⟨q,v,s⟩ := checked p a b e ⟨k,by omega⟩
  have h : Fast.Top c.x 1 (payload p a b) := top p a b
  obtain ⟨o,f⟩ := BinaryCut.reject (c:=c) (k:=k) (t:=t) (i:=offset p k) (m:=6) h (gap p a b k) q
  have u : c.tap (k+1)+↑t=site p a b k := by rw [o];rfl
  refine ⟨u,?_,f,s⟩
  rw [←u]
  exact (BinaryCut.seen h o).trans v

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
