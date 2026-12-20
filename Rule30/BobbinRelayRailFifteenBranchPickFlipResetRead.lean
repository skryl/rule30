import Rule30.BobbinRelayRailFifteenBranchPickFlipResetRun
import Rule30.BobbinRelayRailFifteenBranchPickFlipPhysical

/-!
A reset uses a contact written by its own count. At a common
schedule the contacts are ordinary raw sites of one forward orbit.
For a diagnostic interval, the earlier observation window must
also contain the later output ray.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 5000000

def depth (f : Program) (k : Nat) := spent f 0 k+3
def room (f : Program) (k : Nat) := cursor f k+4750
def clock (f : Program) (k : Nat) := date (room f k) (depth f k)
def port (f : Program) (k : Nat) := cursor f k+19
def site (f : Program) (k : Nat) : Int := ↑(clock f k)-↑(port f k)

variable {f : Program} {j k : Nat} {b : Bool}

theorem bounds (f : Program) (k : Nat) :
    depth f k+470≤room f k ∧ port f k<room f k := by
  have := totals f 0 k
  unfold depth room port cursor
  omega

theorem ordered (f : Program) (k : Nat) : clock f k<clock f (k+1) := by
  have c : (f k).cost≤465 := by cases f k <;> simp [Order.cost]
  obtain ⟨u,r⟩ := endStep f 0 k
  rw [Nat.zero_add] at u r
  have t : depth f (k+1)=depth f k+(f k).cost := by unfold depth;omega
  have h : room f k<room f (k+1) := by
    have := (f k).span
    unfold room cursor;omega
  rw [clock,clock,t]
  exact (Rec.elapsed (fun _ => false) _ _ _ _ (port f k)
    (by have := bounds f k;omega) h (bounds f k).2).1

theorem writes (ok : Legal f 0 (b,0) k) (z : f k=.test) :
    run (RingScan.row (seed b f)) (clock f k) (site f k)=(count b f k==0) := by
  have h := (execute ok).signal z
  have e := observe (seed b f) (room f k) (depth f k) (port f k)
    (by have := bounds f k;omega) (bounds f k).2
  rw [depth,passes_add] at e
  change _=passes (passes _ _) _ (cursor f k+19) at e
  rw [h] at e
  simpa only [site,clock,depth,count,atTime,Cascade.frame,Int.zero_add] using e

theorem transfer (x : Tape) (a : Bool) {p q d e u v : Nat}
    (enough : d+e≤u) (later : u<v) (inside : q<u) :
    let t := date u d
    let s := date v (d+e)
    t<s ∧
    run (Rec.trial (RingScan.row x) t (↑t-↑p) a) (s-t) (↑s-↑q) =
      passes (replace (passes x d) p a) e q := by
  let y := Rec.edited x p (date u d) a
  have z : ∀i<u,y i=replace (passes x d) p a i := by
    intro i hi
    simp only [y,Rec.edited,replace,observe x u d i (by omega) hi]
  have r := Rec.elapsed y u v d e q enough later inside
  exact ⟨r.1,(Rec.placed x _ _ _ _ _ (Nat.le_of_lt r.1)).symm.trans
    (r.2.trans (Rec.equalPasses z e q inside))⟩

theorem forceNext (ok : Legal f 0 (b,0) j) (z : f j=.test) (a : Bool)
    (legal : Legal f (j+1) (a,0) k) (y : f (j+1+k)=.test)
    (u v : Nat) (enough : depth f j+(1+spent f (j+1) k+3)≤u) (later : u<v)
    (inside : cursor f j+104+distance f (j+1) k+19<u) :
    let p := port f j
    let q := cursor f j+104+distance f (j+1) k+19
    let t := date u (depth f j)
    let s := date v (depth f j+(1+spent f (j+1) k+3))
    t<s ∧
    run (Rec.trial (RingScan.row (seed b f)) t (↑t-↑p) a) (s-t) (↑s-↑q) =
      ((result f (j+1) (a,0) k).2==0) := by
  have h := ((execute ok).redirect z a legal).signal y
  have r := transfer (seed b f) a (p:=port f j) enough later inside
  have t := r.2
  rw [depth,passes_add (seed b f),passes_add (replace _ _ _) _ 3] at t
  exact ⟨r.1,t.trans h⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
