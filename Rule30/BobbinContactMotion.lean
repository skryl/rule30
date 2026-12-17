import Rule30.BobbinContactInstall

/-! Initial input positions and the exact half-line dependency cone of the final head. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

theorem coordinate (n t : Nat) :
    Crossing.point (delay n) t (Echo.front 21)=bit n t := by
  unfold Crossing.point Echo.front bit arrival ready Crossing.base
  omega

theorem region (n : Nat) (a b : Bool) (t : Nat) :
    Top (real n a b t) (bit n t) (walk (bits a b) t) := by
  intro j
  have h := (top n a b).run t j
  rw [real,row,Copper.translate,←coordinate,
    show base n+(Crossing.point (delay n) t (Echo.front 21)+↑j)=
      Echo.front 21+↑j+↑t by unfold base Crossing.point;omega]
  exact h

theorem slots (n : Nat) (a b : Bool) :
    let u := bit n 0
    row n a b (u+3)=b ∧ row n a b (u+4)=b ∧ row n a b (u+5)=b ∧
    row n a b (u+6)=(!a) ∧ row n a b (u+7)=(!b) := by
  have h := region n a b 0
  obtain ⟨p,q,r,s,t,_⟩ := inputs a b
  exact ⟨(h 3).trans p,(h 4).trans q,(h 5).trans r,(h 6).trans s,(h 7).trans t⟩

theorem only (n : Nat) (a b : Bool) (i : Int) (h : i<bit n 0+3 ∨ bit n 0+7<i) :
    row n a b i=row n true true i := by
  by_cases e : i<bit n 0
  · have l : base n+i<Echo.front 21 := by
      rw [←coordinate] at e
      unfold Crossing.point base at *
      omega
    rw [row,row,Copper.place,Copper.place,patch,patch,if_pos l,if_pos l]
  have f : Top (row n a b) (bit n 0) (bits a b) := region n a b 0
  have g : Top (row n true true) (bit n 0) (bits true true) := region n true true 0
  rcases h with h|h
  · rw [show i=bit n 0+↑(i-bit n 0).toNat by omega,f,g]
    exact (inputs a b).2.2.2.2.2.2.2 ⟨(i-bit n 0).toNat,by omega⟩
  rw [show i=bit n 0+↑(8:Nat)+↑(i-bit n 0-8).toNat by omega,
    f.higher,g.higher,(inputs a b).2.2.2.2.2.1]

theorem east (n : Nat) (a b : Bool) (t : Nat) (j : Int) (l : bit n t+7<j) :
    real n a b t j=real n true true t j := by
  apply light_cone
  intro i m _
  exact only n a b i (Or.inr (by unfold bit at *;omega))

theorem anchorBit (n : Nat) (a b : Bool) (t : Nat) :
    real n a b t (bit n t)=(walk (bits a b) t).testBit 0 := by
  have h := region n a b t 0
  rwa [Int.natCast_zero,Int.add_zero] at h

theorem pair (n : Nat) (a b : Bool) :
    real n a b write (bit n write)=(!(a && b)) ∧
    real n a b read (bit n read)=(!(a && b)) :=
  ⟨(anchorBit n a b write).trans (recorded a b).1,
    (anchorBit n a b read).trans (recorded a b).2⟩

theorem window (n : Nat) (a b : Bool) (t : Nat) :
    Top (real n a b (ready n+t)) (bit n (ready n+t)) (walk (part a b) t) := by
  have h := region n a b (ready n)
  rw [prepared] at h
  intro j
  rw [real,run_add,show bit n (ready n+t)+↑j=bit n (ready n)+↑j+↑t by unfold bit;omega]
  exact h.run t j

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
