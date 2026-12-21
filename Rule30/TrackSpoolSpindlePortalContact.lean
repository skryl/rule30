import Rule30.TrackSpoolSpindlePortalCadenceSwitch
import Rule30.TrackSpoolSpindlePortalPair

/-!
Two cells return after every pulse. The repeated wall produces
the low branch. A generated pulse termination instead produces
a high bit immediately. Both control the same western register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open HeadContact (Train Clear)
open Cadence (Wall Drives Beats wallpaper)

def seed : Row := fun i=>if 0≤i then wallpaper.testBit (i.toNat%31) else decide (-2≤i)
def patch : Nat := 3+4*Cadence.copies

theorem wall : Wall seed (-1) := by
  intro r
  rw [seed,if_pos (by omega),show ((-1:Int)+1+↑r).toNat=r by omega]

theorem ready : Signal.Ready seed := by unfold Signal.Ready;decide +kernel

theorem reset : ∀i,(-2:Int)≤i → Ruler.frame seed 15 i=seed i := by
  have e : Packet.Has seed (-2) 64 patch := by
    have u : ∀i : Fin 62,patch.testBit (i.val+2)=Cadence.copies.testBit i.val := by
      decide +kernel
    intro i h
    match i with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | i+2 =>
      rw [show (-2:Int)+↑(i+2:Nat)= -1+1+↑(31*0:Nat)+↑i by omega,
        ←wall.known 0 i (by omega)]
      exact (u ⟨i,by omega⟩)
  have v := (e.after (m:=2) 15 (by decide)).replace (m:=2) (b:=3) (by decide)
    (by decide +kernel)
  intro i h
  by_cases u : 0≤i
  · rw [show i=(-1:Int)+1+↑i.toNat by omega,wall.returns,wall]
  have p : i= -2 ∨ i= -1 := by omega
  rcases p with rfl|rfl
  · rw [Ruler.frame,show (-2:Int)+↑(15:Nat)= -2+↑(15:Nat)+↑(0:Nat) by omega,←v 0 (by decide)]
    decide +kernel
  rw [Ruler.frame,show (-1:Int)+↑(15:Nat)= -2+↑(15:Nat)+↑(1:Nat) by omega,←v 1 (by decide)]
  decide +kernel

def clock : Train where
  seed := seed
  site := -2
  period := 15
  active := by decide
  start := by
    refine ⟨ready.1,?_⟩
    intro i h
    rw [seed,if_neg (by omega),decide_eq_false (by omega)]
  ready := reset

def rank (i : Nat) := clock.distance i
def ray (i : Nat) := clock.ray i
def value (m : Nat) := decide (m%2=1)

theorem bounds (i : Nat) :
    i<rank i ∧ rank i<30*2^i ∧ ray i=(-2:Int)-↑(rank i) := by
  have h := clock.bounds i
  rw [Train.spacing,show clock.period=15 by rfl] at h
  exact ⟨h.1,by unfold rank;omega,rfl⟩

theorem active (i m : Nat) :
    let x := clock.phase (2^i*m)
    Signal.Ready x ∧ Clear x (-2) (rank i) ∧ x (ray i)=value m := by
  have p := clock.reset (2^i*m)
  exact ⟨⟨(p _ (by decide)).trans ready.1,(p _ (by decide)).trans ready.2⟩,
    clock.clear i m,clock.value i m⟩

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
