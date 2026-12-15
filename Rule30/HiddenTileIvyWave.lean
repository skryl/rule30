import Rule30.HiddenTileIvyLive

/-! One fixed absolute site sees the marker. On a long interval
of every turn the entire column is independent of future maps
and the eastern suffix. A small set of ticks carries the data. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older newer)
open Rotor.Front.Pair.Compass (bit stock)
open Ruler (frame)

def probe : Int := -16856
def gate : Nat := 24452
def horizon : Nat := 153000

def abnormal (i : Slot) (t : Nat) :=
  t==5 || t==7 || t==9 || t==10 || t==18 ||
    (t==31 && older i) || (t==65 && !older i) || (t==164 && i==0)

def wave (i : Slot) (t : Nat) := bit (17+10*↑t) ^^ abnormal i t
def Signals (r : Nat → Row) (b : Nat → Slot) :=
  ∀k t,t≤horizon → r (period*k+gate+t) probe=wave (b k) t

set_option maxHeartbeats 20000000 in
private theorem finite : ∀i : Slot,∀t : Fin 179,
    (Packet.evolve (packed i) t.val).testBit (386-t.val)=wave i t.val := by
  decide +kernel

variable {x : Row} {i : Slot} {t : Nat}

theorem Trigger.scan (g : Trigger x i) (l : t<179) : run x t (-14)=wave i t := by
  have a := g.raw.after (m:=387-t) t (by omega) (386-t) (by omega)
  have e := finite i ⟨t,l⟩
  dsimp only at e
  rwa [show (-400:Int)+↑t+↑(386-t:Nat)= -14 by omega,e,eq_comm] at a

theorem Trigger.passed (g : Trigger x i) (l : 179≤t) : run x t (-14)=wave i t := by
  have p := times i
  have v : -14≤gap i+↑(tick i)-2 := (by decide : ∀k : Slot,-14≤gap k+↑(tick k)-2) i
  have a := Ash.corridor g.begins (r:=t-tick i) (i:= -14-↑t) (by omega)
  rw [←Ruler.add,show tick i+(t-tick i)=t by omega,
    show 86+tick i+(t-tick i)=86+t by omega,frame,Int.sub_add_cancel,stock] at a
  have z : abnormal i t=false := by
    have u : ¬t=164 := by omega
    simp [abnormal,u,show t≠5 by omega,show t≠7 by omega,show t≠9 by omega,show t≠10 by omega,
      show t≠18 by omega,show t≠31 by omega,show t≠65 by omega]
  rw [a,wave,z,Bool.xor_false]
  exact bit.same (by omega)

theorem Corridor.response (g : Corridor x 16999 i) (l : t≤horizon) :
    run x t (-14)=wave i t := by
  obtain ⟨_,y,h,e⟩ := g
  have a := Ruler.same e t (-14-↑t) (by unfold rail;unfold horizon at l;omega)
  rw [frame,frame,Int.sub_add_cancel] at a
  rw [a]
  rcases Nat.lt_or_ge t 179 with u|u
  · exact h.scan u
  exact h.passed u

theorem wave.signal (i : Slot) : wave i 31=older i := by decide +revert

end Rule30.HiddenTile.Ivy
