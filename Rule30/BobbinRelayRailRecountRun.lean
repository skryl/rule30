import Rule30.BobbinRelayRailRecountFeed

/-!
The compiled one-counter program. All operations use the same profile
and the same zero readout. A debit requires a positive balance. The
schedule uses only command sizes and scan depths.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount
open RingScan Carry Shadow.Control
set_option Elab.async false

def seed (f : Script) := init (feed f 0)
def value (f : Script) : Nat → Nat
  | 0 => 0
  | j+1 => Op.execute (value f j) (f j)
def valid (f : Script) (j : Nat) := ∀ i<j,Op.legal (value f i) (f i)
def cut (f : Script) (j : Nat) := 7+width f 0 j
def bound (f : Script) (j : Nat) := cut f j+depth f 0 j+7*j+120
def time (f : Script) (j r : Nat) := date (bound f j) (depth f 0 j+8+7*r)
def site (f : Script) (j r : Nat) : Int := ↑(time f j r)-↑(cut f j-1 : Nat)
def wire (f : Script) (j i : Nat) : Int := ↑(time f j 0)-↑(cut f j+i : Nat)

variable {f : Script} {j : Nat}

theorem fits (f : Script) (j : Nat) : value f j≤j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [value]
    cases f j with
    | load b => rw [Op.execute,select];split <;> omega
    | feedback b => rw [Op.execute,nor];cases !(positive (value f j) || b) <;> simp
    | _ => rw [Op.execute];omega

theorem move (f : Script) (j : Nat) :
    cut f (j+1)=cut f j+(f j).code.width ∧
    depth f 0 (j+1)=depth f 0 j+(f j).code.depth := by
  unfold cut width depth
  rw [last,last f Pipe.depth,Nat.zero_add,Nat.add_assoc]
  exact ⟨rfl,rfl⟩

theorem reached (h : valid f j) :
    Ready (passes (seed f) (depth f 0 j)) (cut f j) (value f j) (feed f j) := by
  induction j with
  | zero => exact start _
  | succ j ih =>
    have a := ih (fun i hi => h i (by omega))
    rw [expose] at a
    rw [value,(move f j).1,(move f j).2,passes_add]
    exact Op.run _ a (h _ (by omega))

theorem prepared (h : valid f j) :
    Ready (passes (seed f) (depth f 0 j)) (cut f j) (value f j)
      ((f j).code.encode (feed f (j+1))) := by
  have a := reached h
  rwa [expose f j] at a

theorem sampled (h : valid f j) (r : Nat) (l : r≤value f j) :
    run (row (seed f)) (time f j r) (site f j r)=(value f j==r) := by
  have a := (reached h).profile
  rw [show cut f j=cut f j-1+1 by unfold cut;omega] at a
  have t := Stream.marker a r l
  rw [←passes_add,←Nat.add_assoc] at t
  have b := fits f j
  have e := observe (seed f) (bound f j) (depth f 0 j+8+7*r) (cut f j-1)
    (by unfold bound;omega) (by unfold bound;omega)
  simpa only [site,time,atTime,Cascade.frame,Int.zero_add] using e.trans t

theorem zero (h : valid f j) :
    run (row (seed f)) (time f j 0) (site f j 0)=(value f j==0) :=
  sampled h 0 (by omega)

theorem signals (f : Script) (j i : Nat) (hi : i<100) :
    run (row (seed f)) (time f j 0) (wire f j i)=
      passes (passes (seed f) (depth f 0 j)) 8 (cut f j+i) := by
  have e := observe (seed f) (bound f j) (depth f 0 j+8) (cut f j+i)
    (by unfold bound;omega) (by unfold bound;omega)
  rw [passes_add] at e
  simpa only [wire,time,atTime,Cascade.frame,Int.zero_add] using e

theorem order (f : Script) (j r s : Nat) (l : s≤j+1) :
    time f j r<time f (j+1) s := by
  have a : time f j r≤time f j 0 := by unfold time date;omega
  apply Nat.lt_of_le_of_lt a
  obtain ⟨d,e⟩ := move f j
  have h := (f j).cost
  rw [time,time,show depth f 0 (j+1)+8+7*s=depth f 0 j+8+7*0+
    ((f j).code.depth+7*s) by omega]
  exact (Rec.elapsed dark _ _ _ _ 0 (by unfold bound;omega)
    (by unfold bound;omega) (by unfold bound;omega)).1

theorem exterior {k : Nat} (p : 0<k) (cy : ∀ i,f (j+k+i)=f (j+i)) :
    Rec.Ultimately (seed f) := by
  obtain ⟨b,a,l,h⟩ := ultimate p cy
  exact ⟨7+b,a,l,joinRepeats h _ _⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount
