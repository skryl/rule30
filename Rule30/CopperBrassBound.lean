import Rule30.CopperBrassPrefix

/-! A quiet stretch followed by a real low forces a lower bound on either the initial finite patch or its exterior period. This argument uses only finite runs of legal tiles. -/
namespace Rule30.Copper.Brass
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
open HiddenTile.Birch (Exterior)
open Alto hiding step
open Track.Post
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

variable {a b p q n d : Nat}

def idle := Alto.seed (fun _ => false)

theorem overlap (g : follows x u k) (last : n+d<k) (z : ∀i<d,u (n+i)=false)
    (r : Int) (l : wire d<r) (h : r<0) : frame x n r=idle r := by
  rw [cut g _ _ h (by unfold wire at l;omega)]
  have e : ∀i<d,later u n i=(fun _ => false) i := z
  exact (stock_before e l h).trans ((begins _).base _ h).symm

theorem miss (g : follows x u k) (last : n+d<k) (z : ∀i<d,u (n+i)=false)
    (hit : u (n+d)=true) : frame x n (wire d)≠idle (wire d) := by
  have h : wire d<0 := by unfold wire;omega
  rw [cut g _ _ h (by unfold wire;omega),idle,(begins _).base _ h]
  intro same
  have e : ∀i<d,later u n i=(fun _ => false) i := z
  have f := first_wire e
  rw [same,Bool.xor_self,later,hit] at f
  contradiction

theorem limit (g : follows x u k) (last : n+d<k) (z : ∀i<d,u (n+i)=false)
    (hit : u (n+d)=true) (w : Exterior x a p) (r : Exterior idle b q) (l : 0<p) (h : 0<q) :
    524288*d+2<max (a+524288*n) b+p*q := by
  let j : Int := -1-↑(max (a+524288*n) b)
  apply Nat.lt_of_not_ge
  intro e
  have s : wire d≤j-↑(p*q) := by unfold wire j;omega
  have f : Exterior (frame x n) (a+524288*n) p := Seam.forward w _
  have same := Seam.extend f r l h j (by unfold j;omega) (by unfold j;omega)
    (fun i y t => overlap g last z i (by omega) (by unfold j at t;omega))
  exact miss g last z hit (same _ (by omega))

def escapes (u : Nat → Bool) :=
  ∀c,∃n d,n+c≤d ∧ (∀i<d,u (n+i)=false) ∧ u (n+d)=true

theorem no_supply (g : traceOK x u) (e : escapes u) (p : Nat) (l : 0<p) (a : Nat) :
    ¬Exterior x a p := by
  intro h
  obtain ⟨b,q,t,f⟩ := idleExterior
  obtain ⟨n,d,s,z,y⟩ := e (a+b+p*q)
  have r := limit (k:=n+d+1) (fun i _ => g i) (Nat.lt_succ_self _) z y h f l t
  omega

end Rule30.Copper.Brass
