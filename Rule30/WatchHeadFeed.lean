import Rule30.WatchHeadScaleRepeat
import Rule30.Quad.GliderBranchReceiver

/-!
Turn the computed NOR at the comparison writer into a lookup marker.
The lower preparation depends on the original record k and requested
continuation y alone. Changing the decision bit in the diagnostic run
therefore leaves exactly the same lower continuation available.
-/
namespace Rule30.HeadFeed
open Ruler
open HeadCompare (near change writeX replace)
open HeadCascade (Gate Written nor)
open Quad.Glider
open Quad.Glider.Courier (Below rewind)

def vote (k q : Bool) := !k || q

def guard (j : Int) (y : Row) :=
  Courier.paste (fun _ => false) (Branch.guard (j-1) (Branch.socket (j-4) y)) (j-1)

def upper (j : Int) (k : Bool) : Row :=
  fun i => (near k false true).testBit (i-j).toNat

def cache (j : Int) (k : Bool) (y : Row) :=
  rewind (upper j k) (guard j y) j 11

structure Wall (x : Row) (j : Int) (k q : Bool) (y : Row) : Prop where
  gate : Gate x j k q
  below : Below x (cache j k y) j

structure Outlet (x : Row) (j : Int) (q : Bool) (y : Row) : Prop where
  port : Table.Port x j q
  below : Below x y j

structure Pulse (x : Row) (j : Int) (q : Bool) (y : Row) : Prop where
  emit : x j=(!q)
  below : Below x (guard j y) j

variable {x y : Row} {j : Int} {k q : Bool}

theorem Pulse.release (h : Pulse x j q y) :
    frame x 2 (j-4)=q ∧ frame x 2 (j-4+1)=true ∧
    Below (frame x 2) (Branch.socket (j-4) y) (j-4) := by
  have a : Below x (Branch.guard (j-1) (Branch.socket (j-4) y)) (j-1) := by
    intro i hi
    rw [h.below _ (by omega),guard,Courier.paste,if_pos hi]
  have b : Branch.Boundary x (j-1) q := by
    refine ⟨?_,by rw [Int.sub_add_cancel,h.emit]⟩
    rw [h.below _ (by omega),guard,Courier.paste,if_neg (by omega)]
  have t := Branch.guardPair a b
  have d := Branch.guardLow a
  rw [show j-1-3=j-4 by omega] at t d
  exact ⟨t.1,t.2,d⟩

theorem Pulse.route (h : Pulse x j q y) :
    Outlet (frame x 2474) (j-3249) q y := by
  obtain ⟨a,b,d⟩ := h.release
  have p := Branch.accept d a b
  rw [←add,show j-4-3245=j-3249 by omega] at p
  exact ⟨p.1,p.2⟩

theorem Wall.switch (h : Wall x j k q y) (b : Bool) :
    Wall (change x j b) j k b y := by
  refine ⟨h.gate.switch b,?_⟩
  intro i hi
  rw [change,HeadSplit.put,if_neg (by omega),h.below _ hi]

theorem Wall.prepare (h : Wall x j k q y) :
    Below (frame x 11) (guard j y) j := by
  have a : Packet.Has (cache j k y) j 17 (near k false true) := by
    intro i hi
    rw [cache,Courier.rewind_high _ _ _ _ _ (by omega),upper,
      show (j+↑i-j).toNat=i by omega]
  intro i hi
  have z : frame x 11 i=frame (cache j k y) 11 i :=
    HeadCascade.protect h.gate.prefix a h.below _ (by omega)
  exact z.trans (Courier.rewind_low _ _ _ _ _ hi)

theorem Wall.written (h : Wall x j k q y) :
    Written (frame x 10) j (writeX k q) q := by
  have t := h.gate.write
  constructor
  · rw [HeadCompare.Fields,frame,frame,frame,show j+1+↑(10:Nat)=j+10+1 by omega,
      show j+2+↑(10:Nat)=j+10+2 by omega]
    exact t.fields
  rw [frame,show j+3+↑(10:Nat)=j+10+3 by omega]
  exact t.guard

theorem Wall.pulse (h : Wall x j k q y) :
    Pulse (frame x 11) j (vote k q) y := by
  refine ⟨?_,h.prepare⟩
  have u := h.written.emit
  rw [show 11=10+1 by decide,add]
  change step (frame x 10) (j+1)=_
  rw [u]
  cases k <;> cases q <;> rfl

theorem Wall.route (h : Wall x j k q y) :
    Outlet (frame x 2485) (j-3249) (vote k q) y := by
  rw [show 2485=11+2474 by decide,add]
  exact h.pulse.route

theorem Wall.redirect (h : Wall x j k q y) (a b : Bool) :
    let w := replace (frame x 10) j a b
    Pulse (frame w 1) j (a || b) y ∧ Outlet (frame w 2475) (j-3249) (a || b) y := by
  let w := replace (frame x 10) j a b
  have z : Pulse (frame w 1) j (a || b) y := by
    refine ⟨(h.written.patch a b).emit,?_⟩
    intro i hi
    have p := h.prepare i hi
    rw [show 11=10+1 by decide,add] at p
    exact (h.written.below a b (i+1) (by omega)).trans p
  refine ⟨z,?_⟩
  rw [show 2475=1+2474 by decide,add]
  exact z.route

end Rule30.HeadFeed
