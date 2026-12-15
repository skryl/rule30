import Rule30.TwoSixValveDualPulseGate

/-!
At any sufficiently late conditional, the same physical first hit
now receives the opposite branch. The perturbation can precede
the decision by any fixed number of ticks. The comparison uses
the actual detected request, including its ordinary launch date.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Line Port First Listen Machine)
variable {m : Nat}

structure Effect (s : Board) (p : Table m) (u v : Machine m) (d : Nat)
    (b : Port) (z : Line) (lag value : Nat) : Prop where
  valid : Track.Valid s b
  request : Last s v.port b z lag value
  order : u.port.now≤b.now
  scanned : z.now<v.port.now-d
  ready : b.now+lag+3<v.port.now-d
  recorded : b.now+b.ref.length<v.port.now-d
  hit : First (check (altered s p v z d) z b (Log.target value))
    (Track.launch b z lag) v.port.now
  keep : ∀ i, i<index p v →
    altered s p v z d v.port.now (z.sites i)=actual s v.port.now (z.sites i)
  report :
    let i := Log.address (Ray.ROM.length m) (v.first-(m+2))
    altered s p v z d v.port.now (z.sites i)=Track.raw s z v.port.now i
  reverse : zeroWire (altered s p v z d) p v z= !(zeroWire (actual s) p v z)
  branch_change : conditional (p v.pc) →
    (command (altered s p v z d) p v z).2≠(branch s v z p).2

variable {s : Board} {b : Port} {z : Line} {p : Table m} {c : Ray.State m}
variable {u v : Machine m} {d n : Nat} {a : Log.Entry m}

theorem intervention (h : Calibrated s) (t : Dispatch s p u v) (g : Encodes s v a)
    (u0 : Track.Valid s u.port)
    (l : 2*d+5<3*v.digits) : ∃ b z lag value, Effect s p u v d b z lag value := by
  obtain ⟨b,z,lag,value,y,b0,f⟩ := final_request t u0
  have q := aperture g f p l
  obtain ⟨k,e,r⟩ := prior_work h f.found q f.first.1
  have v0 : 0<v.first := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := t
    dsimp;omega
  exact ⟨b,z,lag,value,b0,f,y,k,e,r,unchanged_first h f.found q f.first,
    fun _ j => kept h g f.listen p d j,alarm h g f.listen p d v0,inverse ..,changed s z d⟩

theorem any_delay (h : Calibrated s) (r : Head s) (g : Reach s p c (n+1) v)
    (l : d≤n) : ∃ u b z lag value, Reach s p c n u ∧ Dispatch s p u v ∧
      Effect s p u v d b z lag value := by
  have j := length h r g
  have a := represented h r g
  cases g with
  | more x t =>
    obtain ⟨b,z,k,y,f⟩ := intervention h t a (represented h r x).record.choose_spec.1.valid (d:=d) (by omega)
    exact ⟨_,b,z,k,y,x,t,f⟩

end Rule30.Two.Six.Valve.Dual.Pulse
