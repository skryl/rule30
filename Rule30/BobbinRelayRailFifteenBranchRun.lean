import Rule30.BobbinRelayRailFifteenBranchFeed
import Rule30.BobbinRelayRailFifteenPhysical

/-!
One untouched Rule 30 trajectory. The initial tape and all dates
are computed from instruction words alone. A zero balance forbids
the debit instruction. Every test consumes its input counter.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Mixed
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 5000000

def seed (f : Script) := Rec.concat (7 : Nat).testBit 5 (feed f 0)
def value (f : Script) : Nat → Nat
  | 0 => 0
  | j+1 => (f j).result (value f j)
def valid (f : Script) (j : Nat) := ∀ i<j,(f i).legal (value f i)
def cut (f : Script) (j : Nat) := 5+width f 0 j
def bound (f : Script) (j : Nat) := cut f (j+1)+depth f 0 (j+1)+15*(j+1)+20
def time (f : Script) (j r : Nat) := date (bound f j) (depth f 0 j+(15*r+1))
def site (f : Script) (j r : Nat) : Int := ↑(time f j r)-↑(cut f j-1 : Nat)
def tick (f : Script) (j : Nat) := date (bound f j) (depth f 0 j+3)
def wire (f : Script) (j i : Nat) : Int := ↑(tick f j)-↑(cut f j+i : Nat)

variable {f : Script} {j : Nat}

theorem fits (f : Script) (j : Nat) : value f j≤j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans ((f j).fit _) (Nat.succ_le_succ ih)

theorem move (f : Script) (j : Nat) :
    cut f (j+1)=cut f j+(f j).code.width ∧
    depth f 0 (j+1)=depth f 0 j+(f j).code.depth := by
  unfold cut width depth
  rw [last,last f Counter.Dispatch.Recount.Pipe.depth,Nat.zero_add,Nat.add_assoc]
  exact ⟨rfl,rfl⟩

theorem grows (f : Script) (j : Nat) : bound f j<bound f (j+1) := by
  have := move f (j+1)
  unfold bound
  omega

theorem reached (h : valid f j) :
    Loaded (passes (seed f) (depth f 0 j)) (cut f j) (value f j) (feed f j) := by
  induction j with
  | zero => exact ⟨boot _,Rec.tail _ _ _⟩
  | succ j ih =>
    have a := ih (fun i hi => h i (by omega))
    rw [expose] at a
    rw [value,(move f j).1,(move f j).2,passes_add]
    exact Order.run _ a (h _ (by omega))

theorem prepared (h : valid f j) :
    Loaded (passes (seed f) (depth f 0 j)) (cut f j) (value f j)
      ((f j).code.encode (feed f (j+1))) := by
  have a := reached h
  rwa [expose f j] at a

theorem sampled (h : valid f j) (r : Nat) (l : r≤value f j) :
    run (row (seed f)) (time f j r) (site f j r)=(value f j != r) := by
  have a := (reached h).value
  rw [show cut f j=cut f j-1+1 by unfold cut;omega] at a
  have t := Fifteen.read a l
  rw [←passes_add] at t
  have b := fits f j
  have u := move f j
  have e := observe (seed f) (bound f j) (depth f 0 j+(15*r+1)) (cut f j-1)
    (by unfold bound;omega) (by unfold bound;omega)
  simpa only [site,time,atTime,Cascade.frame,Int.zero_add] using e.trans t

theorem positive (h : valid f j) :
    run (row (seed f)) (time f j 0) (site f j 0)=(value f j != 0) :=
  sampled h 0 (by omega)

theorem signals (f : Script) (j i : Nat) (hi : i<118) :
    run (row (seed f)) (tick f j) (wire f j i)=
      passes (passes (seed f) (depth f 0 j)) 3 (cut f j+i) := by
  have c := (f j).cost
  have u := move f j
  have e := observe (seed f) (bound f j) (depth f 0 j+3) (cut f j+i)
    (by unfold bound;omega) (by unfold bound;omega)
  rw [passes_add] at e
  simpa only [wire,tick,atTime,Cascade.frame,Int.zero_add] using e

theorem order (f : Script) (j r s : Nat) (l : s≤j+1) :
    time f j r<time f (j+1) s := by
  have a : time f j r≤time f j 0 := by unfold time date;omega
  apply Nat.lt_of_le_of_lt a
  obtain ⟨d,e⟩ := move f j
  have h := (f j).cost
  rw [time,time,show depth f 0 (j+1)+(15*s+1)=depth f 0 j+(15*0+1)+
    ((f j).code.depth+15*s) by omega]
  exact (Rec.elapsed dark _ _ _ _ 0 (by unfold bound;omega)
    (grows f j) (by unfold bound;omega)).1

theorem exterior {k : Nat} (p : 0<k) (cy : ∀ i,f (j+k+i)=f (j+i)) :
    Rec.Ultimately (seed f) := by
  obtain ⟨b,a,l,h⟩ := ultimate p cy
  exact ⟨5+b,a,l,joinRepeats h _ _⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Mixed
