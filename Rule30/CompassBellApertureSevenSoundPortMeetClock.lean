import Rule30.CompassBellApertureSevenSoundPortMeetWindow

/-! A local clock at four fixed sites. The word 1001 occurs on
precisely phase 12, followed in space by a high output bit.
On a miss this remains true through the western transient. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def gate (x : Row) := x (-4) && !x (-3) && !x (-2) && x (-1)
def tick (x : Row) := gate x && x 0

def ok (u : Nat) (a b c d e : Bool) : Prop :=
  (a && !b && !c && d)=decide (u=12) ∧
  (a && !b && !c && d && e)=decide (u=12) ∧
  (b,c,d,e)≠(false,false,true,false)

instance okDecidable (u : Nat) (a b c d e : Bool) : Decidable (ok u a b c d e) := by
  unfold ok
  infer_instance

def Regular (x : Row) (t : Nat) :=
  ok (t%13) (x (-4)) (x (-3)) (x (-2)) (x (-1)) (x 0)

variable {x y : Row} {m n t : Nat}

theorem Regular.gated (h : Regular x t) :
    gate x=decide (t%13=12) ∧ tick x=decide (t%13=12) :=
  ⟨h.1,h.2.1⟩

theorem Regular.silent (h : Regular x t) : ¬Sound.alarmBit.fires x :=
  mt (Sound.alarmBit_iff x).mp h.2.2

theorem Regular.copy (h : Regular x t) (g : ∀i : Int,-4≤i → i≤0 → x i=y i) :
    Regular y t := by
  rw [Regular,←g (-4) (by decide) (by decide),←g (-3) (by decide) (by decide),
    ←g (-2) (by decide) (by decide),←g (-1) (by decide) (by decide),←g 0 (by decide) (by decide)]
  exact h

theorem plain (h : Lower x 0 t) : Regular x t := by
  have a : ∀u : Fin 13,ok u.val (ground u.val 4) (ground u.val 3)
      (ground u.val 2) (ground u.val 1) (ground u.val 0) := by decide +kernel
  have b := h.phase (u:=t%13) (by omega)
  have g := a ⟨t%13,by omega⟩
  dsimp only at g
  rw [←b 4,←b 3,←b 2,←b 1,←b 0] at g
  exact g

private def verify (u : Nat) :=
  let z := evolve prism u
  let read := fun i => z.testBit (11-u+i)
  ok u (read 0) (read 1) (read 2) (read 3) (read 4)

private instance checkable (u : Nat) : Decidable (verify u) := by
  unfold verify
  infer_instance

theorem passing (h : date m-11≤t) (l : t≤date m) : Regular (run (west m) t) t := by
  let u := t-(date m-11)
  have e : u≤11 := by unfold u;omega
  have a : ∀k : Fin 12,verify k.val := by decide +kernel
  have g := a ⟨u,by omega⟩
  have b := (window m).after (m:=16-u) u (by omega)
  rw [←run_add,show date m-11+u=t by unfold u;omega] at b
  dsimp only [verify] at g
  rw [b _ (by omega),b _ (by omega),b _ (by omega),b _ (by omega),b _ (by omega),
    show (-15:Int)+↑u+↑(11-u+0:Nat)= -4 by omega,
    show (-15:Int)+↑u+↑(11-u+1:Nat)= -3 by omega,
    show (-15:Int)+↑u+↑(11-u+2:Nat)= -2 by omega,
    show (-15:Int)+↑u+↑(11-u+3:Nat)= -1 by omega,
    show (-15:Int)+↑u+↑(11-u+4:Nat)=0 by omega] at g
  rw [Regular,show t%13=u by unfold u date;unfold date at h l;omega]
  exact g

theorem regularWest (l : t≤date m) : Regular (run (west m) t) t := by
  by_cases a : date m-11≤t
  · exact passing a l
  exact (plain (Sound.Port.wall t)).copy fun i hi _ =>
    ((westFlight m t).2 i (by unfold pin;omega)).symm

theorem unbroken (l : m≤n) (t : Nat) : Regular (run (row m n) t) t := by
  by_cases h : t≤date m
  · exact (regularWest h).copy fun i _ hi => (joined l h i hi).symm
  exact plain (settled l (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
