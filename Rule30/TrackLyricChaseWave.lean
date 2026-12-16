import Rule30.CompassQueueFlareCutPin
import Rule30.Center

/-! A local test for a persistent westbound signal. Its two columns need no
time reference. Every passing wave profile forces an eleven-tick change,
which propagates to at least one of the two columns by left permutivity. -/
namespace Rule30.TrackLyric.Chase
open Rotor.Front.Pair.Compass.Queue.Flare
open Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 900000

def monitor (x : Row) (t : Nat) :=
  run x t 1≠run x (t+11) 1 ∨ run x t 2≠run x (t+11) 2

variable {x : Row} {a : Int} {b : Bool} {S D n : Nat}

theorem notch (h : Cut.PulseAt x a b) :
    x (a-3)=true ∧ run x 11 (a-3)=false := by
  have west : Has x (a-14) 14 0xe6e := by
    intro i l
    rw [h.1 _ (by omega),show (47:Int)+(a-14+↑i-a)=33+↑i by omega]
    exact (by decide +kernel : ∀j : Fin 14,
      (0xe6e:Nat).testBit j.val=bit (33+↑j.val)) ⟨i,l⟩
  have wave : Has x (a-14+↑(14:Nat)) 10 (Cut.profile b) := by
    rw [show a-14+↑(14:Nat)=a by omega,←h.2]
    exact fun _ l => Center.word_bit x a l
  have r := (west.append wave).after 11 (m:=2) (by decide) 0 (by decide)
  rw [show (a:Int)-14+↑(11:Nat)+↑(0:Nat)=a-3 by omega] at r
  rw [h.1 _ (by omega),show (47:Int)+(a-3-a)=44 by omega,←r]
  cases b <;> decide +kernel

/-- A single discrepancy forces a local witness, including at the endpoint. -/
theorem reach (h : run x S (1-↑n)≠run x (S+11) (1-↑n)) :
    ∃t,S≤t ∧ t≤S+n ∧ monitor x t := by
  apply Classical.byContradiction
  intro miss
  apply h
  apply Center.recover (i:=2)
  intro t l
  rw [←run_add,←run_add,show S+11+t=S+t+11 by omega]
  constructor
  · exact Classical.byContradiction fun ne => miss ⟨S+t,by omega,by omega,Or.inr ne⟩
  · exact Classical.byContradiction fun ne => miss ⟨S+t,by omega,by omega,Or.inl ne⟩

theorem moving (h : Cut.PulseAt (run x (D+9)) (-4) b) (k : Nat) :
    ∃t,D+9+26*k≤t ∧ t≤D+17+39*k ∧ monitor x t := by
  have u := notch (h.flight k)
  rw [←run_add,←run_add,show (-4:Int)-13*↑k-3=1-↑(8+13*k:Nat) by omega] at u
  obtain ⟨t,l,v,m⟩ := reach (n:=8+13*k) (S:=D+9+26*k) (x:=x) (by rw [u.1,u.2];decide)
  exact ⟨t,l,by omega,m⟩

/-- A reader starting u ticks after D can finish the comparison within
⌊u/2⌋+52 ticks, independently of all data east of the wave. -/
theorem recurs (h : Cut.PulseAt (run x (D+9)) (-4) b) (u : Nat) :
    ∃t,D+u≤t ∧ t+11≤D+u+u/2+52 ∧ monitor x t := by
  obtain ⟨t,l,v,m⟩ := moving h ((u+16)/26)
  exact ⟨t,by omega,by omega,m⟩

end Rule30.TrackLyric.Chase
