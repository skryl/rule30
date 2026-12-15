import Rule30.CompassBellApertureSevenSoundPortLogicProof

/-!
An individual edit on any noninitial launch of a halting run
prevents the first break and every later break. The two generated
symbols on input 011 reach the moving head 24 ticks apart.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option Elab.async false

private def bound (p a b : Bool) (k : Nat) :=
  match p,a,b,k with
  | false,false,_,1 => 338
  | false,false,_,_ => 442
  | false,true,false,1 => 273
  | false,true,false,2 => 260
  | false,true,false,_ => 572
  | false,true,true,1 => 390
  | false,true,true,2 => 468
  | false,true,true,3 => 754
  | false,true,true,_ => 962
  | true,_,_,1 => 234
  | true,_,_,_ => 182

private theorem check :
    ∀p a b,accepts p a b=true → ∀j : Fin (index a b),
      let k := j.val+1
      let t := time p a b k
      Canal.inspect (Duo.checkFlip (offset p k+t) (bound p a b k-t)) t 0 (payload p a b)=true := by
  intro p a b
  cases p <;> cases a <;> cases b <;> decide +kernel

variable (p a b : Bool)

theorem veto (e : accepts p a b=true) {k : Nat} (z : 0<k) (l : k≤index a b) :
    Duo.Veto (physical p a b) (time p a b k) (site p a b k) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt z)
  have q := check p a b e ⟨i,by omega⟩
  have h := (exposed p a b e l).2.2.2
  apply Duo.veto (deliver p a b e).2.2.2.2 (by unfold date;omega)
  rw [site,show (1:Int)+↑(offset p (i+1))+↑(time p a b (i+1))=
    0+1+↑(offset p (i+1)+time p a b (i+1)) by omega]
  exact Duo.mute q

theorem effect (e : accepts p a b=true) {k : Nat} (z : 0<k) (l : k≤index a b) :
    let c := clock p a b
    let t := time p a b k
    let r := c.tap (k+1)+↑t
    let u := Canal.Fork.viewed c (k+1) t 0
    let w := (source p a b k).tape
    Binary.parse c 6 (c.row (duration p a b k)) k w=true ∧
    r=site p a b k ∧ run c.x t r=w.headD p ∧
    (∀j v,Binary.parse c 6 u j v=false) ∧
    Duo.Veto c.x t r := by
  intro c t r u w
  have g : Live p a b k := fun i h=>(stops p a b e).1 i (by omega)
  obtain ⟨a1,a2,a3,_⟩ := exposed p a b e l
  refine ⟨((rankAt p a b g).2.1 ..).mpr ⟨rfl,rfl⟩,a1,?_,?_,?_⟩
  · rw [show r=site p a b k from a1]
    exact a2
  · unfold BinaryCut.Rejected at a3
    rw [BinaryCut.same] at a3
    exact a3
  rw [show r=site p a b k from a1]
  exact veto p a b e z l

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
