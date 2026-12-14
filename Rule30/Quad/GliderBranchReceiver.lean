import Rule30.Quad.GliderBranchClock

/-! A two-tick comparison at a prescribed time. The lower preparation
uses only the time and intended continuation. Neither the incoming
selector nor the arithmetic data enter the inverse computation. -/
namespace Rule30.Quad.Glider.Branch
open Ruler Packet
open Courier (Below rewind)
open Table (Stable)

def carrier (j : Int) (r : Nat) : Row := fun k =>
  (Tally.tile (.probe false false) r).testBit ((k-j)%2524).toNat

variable {x y : Row} {j k : Int} {q : Bool} {r t : Nat}

theorem carrierCard (j : Int) (r : Nat) (k : Int) (e : (k-j)%2524=0) :
    Has (carrier j r) k 2524 (Tally.tile (.probe false false) r) := by
  intro i hi
  rw [carrier,show ((k+↑i-j)%2524).toNat=i by omega]

theorem carrierNext (j : Int) (r : Nat) : frame (carrier j r) 1=carrier j (r+1) := by
  funext i
  let k := i-(i-j)%2524
  have a := carrierCard j r k (by unfold k;omega)
  have b := carrierCard j r (k+2524) (by unfold k;omega)
  have h := Tally.advance a (Tally.seam b) ((i-j)%2524).toNat (by omega)
  rw [show k+↑((i-j)%2524).toNat=i by unfold k;omega] at h
  exact h.symm

theorem carrierFrame (j : Int) (r t : Nat) :
    frame (carrier j r) t=carrier j (r+t) := by
  induction t with
  | zero => rw [origin,Nat.add_zero]
  | succ t ih => rw [add,ih,carrierNext,Nat.add_assoc]

theorem carrierQuiet (j : Int) (t : Nat) : Stable (carrier j 32) j 76 t := by
  intro i hi
  rw [carrierFrame,show 76+i=44+(32+i) by omega]
  exact Tally.seam (carrierCard j (32+i) j (by omega))

def guard (j : Int) (y : Row) := rewind (fun _ => true) y (j-3) 2

def arrange (j : Int) (t : Nat) (y : Row) :=
  rewind (carrier j 32) (guard j y) j t

theorem guardBits (h : Below x (guard j y) j) :
    x (j-3)=true ∧ x (j-2)=true ∧ x (j-1)=true := by
  have a (i : Int) (lo : j-3≤i) (hi : i<j) : x i=true :=
    (h i hi).trans (Courier.rewind_high _ _ _ _ _ lo)
  exact ⟨a _ (by omega) (by omega),a _ (by omega) (by omega),a _ (by omega) (by omega)⟩

theorem guardLow (h : Below x (guard j y) j) : Below (frame x 2) y (j-3) := by
  have a : frame x 1 (j-2)=frame (guard j y) 1 (j-2) := by
    rw [Courier.tick,Courier.tick,show j-2+1=j-1 by omega,
      (guardBits h).2.1,(guardBits h).2.2,guard,
      Courier.rewind_high _ _ _ _ _ (by omega),Courier.rewind_high _ _ _ _ _ (by omega)]
    cases x (j-2+2) <;> cases rewind (fun _ => true) y (j-3) 2 (j-2+2) <;> decide
  have e := (h.tick.next a).tick
  rw [←add,←add,show j-2+1-2=j-3 by omega] at e
  intro i hi
  exact (e _ hi).trans (Courier.rewind_low _ _ _ _ _ hi)

theorem guardPair (h : Below x (guard j y) j) (a : Boundary x j q) :
    frame x 2 (j-3)=q ∧ frame x 2 (j-3+1)=true := by
  obtain ⟨l,m,n⟩ := guardBits h
  have p : frame x 1 (j-3)=false := by
    rw [Courier.tick,show j-3+1=j-2 by omega,show j-3+2=j-1 by omega,l,m,n];rfl
  have r : frame x 1 (j-2)=false := by
    rw [Courier.tick,show j-2+1=j-1 by omega,show j-2+2=j by omega,m,n,a.1];rfl
  have s : frame x 1 (j-1)=q := by
    rw [Courier.tick,show j-1+1=j by omega,show j-1+2=j+1 by omega,n,a.1,a.2]
    cases q <;> decide
  rw [show 2=1+1 by decide,add,show j-3+1=j-2 by omega,Courier.tick,Courier.tick (frame x 1) (j-2),
    show j-3+1=j-2 by omega,show j-3+2=j-1 by omega,show j-2+1=j-1 by omega,show j-2+2=j by omega,
    p,r,s,Courier.tick,a.1,a.2]
  cases q <;> cases x (j+2) <;> decide

theorem Signal.guard (h : Signal x j t q) (a : Below x (arrange j t y) j) :
    Below (frame x t) (Branch.guard j y) j := by
  have g : Stable (arrange j t y) j 76 t := by
    intro i hi k hk
    rw [arrange,same (Courier.rewind_high _ _ _ _) i _ (by omega)]
    exact carrierQuiet _ _ i hi k hk
  have e := h.quiet.equal g a
  intro i hi
  exact (e _ hi).trans (Courier.rewind_low _ _ _ _ _ hi)

def socket (j : Int) (y : Row) :=
  Table.prepare (j-492) (Table.place (j-3245) Table.track y)

theorem accept (a : Below x (socket j y) j) (b : x j=q) (c : x (j+1)=true) :
    Table.Port (frame x 2472) (j-3245) q ∧ Below (frame x 2472) y (j-3245) := by
  have e : j-492+492=j := Int.sub_add_cancel _ _
  obtain ⟨p,r⟩ := Table.enter (j:=j-492) (y:=Table.place (j-3245) Table.track y)
    (by rw [e];exact a) (q:=q) (by rwa [e]) (by rwa [e])
  rw [show j-492=j-3245+2753 by omega] at p r
  rw [show 2472=358+2114 by decide,add]
  exact Table.launch r p

theorem Signal.route (h : Signal x j t q) (a : Below x (arrange j t (socket (j-3) y)) j) :
    Table.Port (frame x (t+2474)) (j-3248) q ∧ Below (frame x (t+2474)) y (j-3248) := by
  have w := h.guard a
  obtain ⟨p,r⟩ := guardPair w h.test
  have z := accept (guardLow w) p r
  rwa [←add,←add,show j-3-3245=j-3248 by omega,show t+2+2472=t+2474 by omega] at z

end Rule30.Quad.Glider.Branch
