import Rule30.BobbinRelayRailTwentyThreeWatch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A fixed 1281-cell converter receives the array's 23-tick clock.
It emits two opposite alternating raw columns. Its output pair has
period two on every ordinary tick while its full period is 46.
-/

def bits : Nat :=
  0x1566662405713799833646fda04b9d78449e88d261417b874ad557939106b6e4629b0efe1369a8b9f5848e08f8ba1918eec7ad0df3162fe1e698b5b6e5546576021defd8bf498266ebb1d5b96a600e9c35349f309949a566f950a77203fdd9b129a178bd36ede5439c5d8a9a60380180ae61264f5609f60a2b87c0bc5d1bf9da0b9b8eaf63419c1689dc01db80bdf3b06459357d767bf31563181fc4c215a8326

def word (d : Nat) := Watch.advance 1279 ((clock++clock).take d) bits
def incoming (d : Nat) := Twin.readEnd 297 (Watch.advance 297 (clock.take d) base)

theorem update (d : Fin 46) :
    Repeat.nextBits (incoming (d.val%23)) (word d.val)%2^1281=word ((d.val+1)%46) := by
  revert d; decide +kernel

theorem emits (d : Fin 46) :
    (word d.val).testBit 1280=decide (d.val%2=0) ∧
    (word d.val).testBit 1279=decide (d.val%2=1) := by
  revert d; decide +kernel

theorem clock_level (a : Data) (i t : Nat) :
    level (run (board 0 a) t) (299*↑i+↑t)=incoming (t%23) := by
  have h := cycle (load 0 a) (t/23)
  have r := Layer.shift h (clock.take (t%23)) (Watch.part clocked _)
    (fun j => Watch.part (flips (phase (a j) (t/23))) _)
  have e : (clock.take (t%23)).length=t%23 := by
    rw [List.length_take,show clock.length=23 by rfl,Nat.min_eq_left (by omega)]
  have f := r.east i
  rw [e,←run_add,show 23*(t/23)+t%23=t by omega,
    show (0:Int)+↑(23*(t/23):Nat)+↑(t%23:Nat)+299*(↑i+1)=
      299*↑i+↑t+↑(297+2:Nat) by omega] at f
  exact Block.sends (l:=297) f

theorem drive {x : Row} {a : Data} {i : Nat}
    (e : ∀ j≥299*(i:Int), x j=board 0 a j) (t : Nat) :
    level (run x t) (299*↑i+↑t)=incoming (t%23) := by
  rw [←clock_level a i t,level,level]
  have u := Ruler.same e t (299*↑i+1) (by omega)
  have v := Ruler.same e t (299*↑i) (by omega)
  rw [frame,frame,show 299*(i:Int)+1+↑t=299*↑i+↑t+1 by omega] at u
  rw [frame,frame] at v
  rw [u,v]

variable {x : Row} {a : Data} {i : Nat}

theorem cycle_word (e : ∀ j≥299*(i:Int), x j=board 0 a j)
    (b : Block x (299*↑i) 1281 bits) (t : Nat) :
    Block (run x t) (299*↑i+↑t) 1281 (word (t%46)) := by
  induction t with
  | zero =>
    rw [run,Int.natCast_zero,Int.add_zero]
    exact b.restrict (by decide +kernel)
  | succ t ih =>
    have u := (ih.tick (drive e t)).restrict (t:=word ((t+1)%46)) (by
      simpa only [show t%46%23=t%23 by omega,show (t%46+1)%46=(t+1)%46 by omega] using
        update ⟨t%46,by omega⟩)
    rw [show 299*(i:Int)+↑(t+1:Nat)=299*↑i+↑t+1 by omega,run]
    exact u

theorem pair (e : ∀ j≥299*(i:Int), x j=board 0 a j)
    (b : Block x (299*↑i) 1281 bits) (t : Nat) :
    frame x t (299*↑i-1281)=decide (t%2=0) ∧
      frame x t (299*↑i-1281+1)=decide (t%2=1) := by
  have q := cycle_word e b t
  have u := q 1280 (by decide)
  have v := q 1279 (by decide)
  have f := emits ⟨t%46,by omega⟩
  dsimp only at f
  rw [western,f.1,show t%46%2=t%2 by omega,
    show 299*(i:Int)+↑t-1-↑(1280:Nat)=299*↑i-1281+↑t by omega] at u
  rw [western,f.2,show t%46%2=t%2 by omega,
    show 299*(i:Int)+↑t-1-↑(1279:Nat)=299*↑i-1281+1+↑t by omega] at v
  exact ⟨u,v⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
