import Rule30.TwoSixValveArchiveCopy

/-!
Reattach the full earlier data under the current control label,
preserving the receiving predicate. Source address, target address
and count suffice. No caller supplies a replacement digit list.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Track (Port Valid Pass Machine Move)
open Log (address Entry)
open Dual (offset)
open Square (anchor Recover)
variable {m : Nat}

def Reload (s : Board) (u v : Machine m) (k : Nat) (q : Machine m) :=
  ∃ b y, Mirror s (anchor s (offset v+k)) (offset u) k b ∧
    Copy s (Ray.ROM.length m) b (u.first+1) (u.digits-1) y ∧
    q=⟨y,v.pc,v.first,u.digits⟩

variable {s : Board} {u v q : Machine m} {k : Nat} {a : Entry m}

theorem reload (h : Calibrated s) (e : k≤3) (g : Saved s (Ray.ROM.length m) u.first
    (a.2.map Dual.symbol)) (d : u.digits=a.2.length) (x : 0<u.digits)
    (l : offset u+3*u.digits≤offset v) :
    Reload s u v k q ↔ Recover s v.first k (v.pc,a.2) q := by
  let o := Ray.ROM.length m
  let c := anchor s (offset v+k)
  obtain ⟨b,ds,f⟩ : ∃ b ds, a.2.map Dual.symbol=b::ds := by
    cases z : a.2 with
    | nil => rw [z] at d;have t : u.digits=0 := d;omega
    | cons y ys => exact ⟨_,_,rfl⟩
  have t : u.digits=ds.length+1 := by
    simpa only [List.length_map,List.length_cons,←d] using congrArg List.length f
  have y : Saved (s.after c.now) o u.first (b::ds) := by
    rw [←f,show c.now=0 by rfl,Log.after_zero];exact g
  have r : address o (u.first+(b::ds).length)≤c.width := by
    simp only [offset,address,c,o,anchor,List.length_cons] at l ⊢
    omega
  have h0 : Valid s c := Square.anchored h _
  have head (p : Port) : Mirror s c (offset u) k p ↔ Square.Seal s (offset v) k b p :=
    mirror h0 e (y.first r)
  have rest {p : Port} (f0 : Square.Seal s (offset v) k b p) (m0 : Port) :
      Copy s o p (u.first+1) (u.digits-1) m0 ↔ Pass s p ds m0 := by
    obtain ⟨h1,z,_⟩ := Move.result h0 f0 (by omega)
    rw [t,Nat.add_sub_cancel]
    apply copy h1 (y.tail h0 r f0 (by omega))
    simp only [address,List.length_cons] at r ⊢
    omega
  constructor
  · rintro ⟨p,w,a,b0,rfl⟩
    have y0 := (head p).mp a
    exact ⟨b,ds,p,w,f,y0,(rest y0 w).mp b0,by rw [d]⟩
  rintro ⟨b',ds',p,w,y0,r0,a0,rfl⟩
  change a.2.map Dual.symbol=b'::ds' at y0
  rw [f] at y0
  obtain ⟨rfl,rfl⟩ := List.cons.inj y0
  exact ⟨p,w,(head p).mpr r0,(rest r0 w).mpr a0,by rw [d]⟩

end Rule30.Two.Six.Valve.Archive
