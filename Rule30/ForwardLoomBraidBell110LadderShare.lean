import Rule30.ForwardLoomBraidBell110LadderInstall

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

variable {n k t : Nat} {i : Int} {east : Row}

theorem support (n : Nat) (east : Row) (t : Nat) (i : Int) (l : -10051-↑(period*n:Nat)+↑t≤i) :
    run (install n east) t i=run (board east) t i := by
  apply light_cone
  intro j a _
  exact shared n east (by omega)

theorem sample (n : Nat) (east : Row) (u : k≤n) :
    probe (install n east) k=probe (board east) k := by
  have t := Nat.mul_le_mul_left period u
  rw [East.physical,East.physical,support _ _ _ _ (by omega),
    support _ _ _ _ (by omega),support _ _ _ _ (by omega)]

theorem silent (n : Nat) (east : Row) (l : k≤n+1) :
    Silent (install n east) k ↔ Silent (board east) k := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro u
  rw [sample _ _ (by omega)]

theorem fires (n : Nat) (east : Row) (l : k≤n) :
    Fires (install n east) k ↔ Fires (board east) k := by
  rw [Fires,Fires,silent _ _ (by omega),sample _ _ l]

theorem earlier (n : Nat) (east : Row) (l : t≤period*n+1321) :
    mark (install n east) t ↔ mark (board east) t := by
  apply forall_congr'
  intro i
  change run (install n east) (t+i.val) sensor=_ ↔ run _ _ _=_
  rw [support _ _ _ _ (by unfold sensor;omega)]

theorem spatial (n : Nat) (east : Row) (l : t≤period*n+1321) :
    alarm (install n east) t ↔ alarm (board east) t := by
  rw [alarm,alarm,Cert.fires,Cert.fires]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro u
  rw [support _ _ _ _ (by omega)]

theorem early (g : Fires (board east) k) (l : k<n) :
    First (mark (install n east)) (due k) ∧ First (alarm (install n east)) (due k) := by
  obtain ⟨a,b⟩ := (initial east).first g
  have p : due k≤period*n+1321 := Nat.add_le_add_right (Nat.mul_le_mul_left period l) _
  refine ⟨⟨(earlier _ _ p).mpr a.1,?_⟩,⟨(spatial _ _ p).mpr b.1,?_⟩⟩
  · exact fun u m q => a.2 u m ((earlier _ _ (by omega)).mp q)
  exact fun u m q => b.2 u m ((spatial _ _ (by omega)).mp q)

theorem terminal (s : Silent (board east) n) :
    Station (run (install n east) (period*n)) true :=
  (init _ _).final ((silent _ _ (by omega)).mpr s)

theorem released (s : Silent (board east) n) :
    End (run (install n east) (period*(n+1))) (probe (board east) n) := by
  have p := (terminal s).release
  rw [←run_add,←Nat.mul_succ,←show probe _ n=read _ from
    (rfl : probe (install n east) n=read (face (run (install n east) (period*n)))),
    sample _ _ (by omega)] at p
  exact p

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
