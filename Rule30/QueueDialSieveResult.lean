import Rule30.QueueDialSieveSlots

/-! The halt tag starts at the site where the command is decoded.
It returns one site per ordinary tick. The observation uses a
binary comparison stream and a startup marker. No freshness bit
or second packet channel supplies a command. This entire reader
is external to Rule 30. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "flow" => HiddenTile.Ivy.Fifo.line

variable (p : CTS.Program)

def report (x : Row) (n u : Nat) :=
  ∃d s q,(run x d 0 && !Kite.last x d)=true ∧
    path p (trace x d) d n s ∧ find (trace x d) s q ∧
    answer (trace x d) s q=none ∧ u=d+6*s+q+q

def halts (x : Row) := ∃n u,report p x n u

variable (w : Word)

theorem exact (n u : Nat) :
    report p (Orbit.code.row w) n u ↔
    (∀i<n,flow p w i≠[]) ∧ flow p w n=[] ∧ u=body w+6*(2^(3*n)*2)+6*n := by
  simp only [report,Kite.triggered,Orbit.starts]
  constructor
  · rintro ⟨d,s,q,rfl,h,l,f,rfl⟩
    rw [physical,route] at h
    obtain ⟨prior,g⟩ := invariant p w n s h
    rw [physical,g,picked] at l
    rw [physical,g,l,decoded,List.head?_eq_none_iff] at f
    refine ⟨prior,f,?_⟩
    rw [l,g,f,site,release,body];omega
  rintro ⟨prior,e,rfl⟩
  obtain ⟨s,a,h⟩ := Orbit.reaches p w n prior
  have r := (Ridge.route p w n s).mpr ((Ripple.route p w n s).mpr ⟨a,h⟩)
  have y := (invariant p w n s r).2
  refine ⟨_,s,site n (flow p w n),rfl,by rw [physical,route];exact r,?_,?_,?_⟩
  · rw [physical,y,picked]
  · rw [physical,y,decoded,e];rfl
  rw [y,e,site,release,body];omega

theorem equivalent (n u : Nat) :
    report p (Orbit.code.row w) n u ↔ ∃t,Ridge.report p (Orbit.code.row w) n t ∧ u=t+6*n := by
  simp only [exact,Ridge.exact]
  constructor
  · rintro ⟨l,g,h⟩;exact ⟨_,⟨l,g,rfl⟩,h⟩
  rintro ⟨t,⟨l,g,rfl⟩,h⟩;exact ⟨l,g,h⟩

theorem unique {n u m v : Nat} (g : report p (Orbit.code.row w) n u)
    (h : report p (Orbit.code.row w) m v) : n=m ∧ u=v := by
  obtain ⟨t,r,rfl⟩ := (equivalent ..).mp g
  obtain ⟨s,l,rfl⟩ := (equivalent ..).mp h
  obtain ⟨rfl,rfl⟩ := Ridge.unique p w r l
  exact ⟨rfl,rfl⟩

theorem agrees : halts p (Orbit.code.row w) ↔ Ridge.halts p (Orbit.code.row w) := by
  constructor
  · rintro ⟨n,u,g⟩
    obtain ⟨t,h,_⟩ := (equivalent ..).mp g
    exact ⟨n,t,h⟩
  rintro ⟨n,t,g⟩
  exact ⟨n,_,(equivalent ..).mpr ⟨t,g,rfl⟩⟩

theorem fixed (a : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (Orbit.code.row (Penta.CM.input a s)) ↔ Two.CM.Terminates a s :=
  (agrees ..).trans (Ridge.fixed a s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
