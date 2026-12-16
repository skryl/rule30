import Rule30.DoubleRelayBobbinTrackLatchDuoMeterRead

/-! Five startup samples at site 7 recover the phase on a quiet
orbit. Other prefixes choose phase zero. Any single phase works
for recurrent detection on a positive orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Meter
open Rotor.Front.Pair.Compass.Queue.Flare
open Rule30.ForwardLoom.Echo (reading)
set_option Elab.async false

def key (v : Nat → Bool) :=
  (v 0).toNat+2*(v 1).toNat+4*(v 2).toNat+8*(v 3).toNat+16*(v 4).toNat

def phaseAt : Nat → Nat
  | 6 => 0
  | 19 => 1
  | 9 => 2
  | 4 => 3
  | 18 => 4
  | 25 => 5
  | 28 => 6
  | 14 => 7
  | 23 => 8
  | 27 => 9
  | 13 => 10
  | _ => 0

def sync (x : Row) (t : Nat) := phaseAt (key (fun j => run x (t+j) 7))

def mismatch (x : Row) (t k : Nat) :=
  run x (t+5+k) (probe (sync x t+5+k))≠expected (sync x t+5+k)

private theorem key_ok (q : Nat) :
    phaseAt (key (fun j => (model (q+j)).2))=q%11 := by
  have h : ∀i : Fin 11,phaseAt (key (fun j => (model (i.val+j)).2))=i.val := by decide +kernel
  have f : (fun j => (model (q+j)).2)=(fun j => (model (q%11+j)).2) := by
    funext j
    rw [model,model,show (q+j)%11=(q%11+j)%11 by omega]
  rw [f]
  exact h ⟨q%11,by omega⟩

variable {x : Row} {n : Nat}

theorem calm (h : Armed x (site n)) (r : ¬rings x) (t : Nat) :
    reading x 6 t=model (t+7*n) := by
  have g := Rule30.ForwardLoom.Echo.idle h r
  rw [reading,g 6 (by unfold site;omega),g (6+1) (by unfold site;omega),model]
  exact Prod.ext (same (by unfold site;omega)) (same (by unfold site;omega))

theorem calibrated (h : Armed x (site n)) (r : ¬rings x) (t : Nat) :
    sync x t=(t+7*n)%11 := by
  have f : (fun j => run x (t+j) 7)=(fun j => (model (t+7*n+j)).2) := by
    funext j
    rw [show t+7*n+j=t+j+7*n by omega]
    exact congrArg Prod.snd (calm h r (t+j))
  rw [sync,f,key_ok]

theorem silence (h : Armed x (site n)) (r : ¬rings x) (t k : Nat) :
    ¬mismatch x t k := by
  have f : reading x 6 (t+5+k)=model (sync x t+5+k) := by
    rw [calm h r,calibrated h r,model,model,
      show (t+5+k+7*n)%11=((t+7*n)%11+5+k)%11 by omega]
  have g := routine (sync x t+5+k)
  rw [←f,reading] at g
  apply not_not_intro
  unfold probe
  unfold good at g
  split <;> split at g <;> first | exact g | contradiction

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Meter
