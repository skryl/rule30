import Rule30.WatchHeadBalancesDecode

/-!
A comparison by time of flight. The left 18-bit packet carries two
literal records. A distant signal at twice the flight time from its
leading one either arrives just in time or is absent. At the meeting
point the bit is the complement of that decision.
-/
namespace Rule30.HeadCompare

open Packet (Has evolve agree)
open Plan.Packed (join)

/-- The distance parameter is the number of 2,048-tick delays. -/
def ticks (a : Nat) := 981+2048*a

def store (x y z : Bool) : Nat :=
  0x38300 + 2*x.toNat + 4*y.toNat + (z ^^ (x && y)).toNat

def near (x y z : Bool) : Nat := 18280 + 2*x.toNat + 4*y.toNat + z.toNat

def high (r e : Bool) : Nat := if r then 4986 else if e then 1783 else 1
def offer (x y z r e : Bool) := join 1 17 (near x y z) (high r e)

def mark (r e : Bool) := r.toNat + 2*e.toNat

structure Path (v : Row) (j : Int) (a : Nat) (x y z r e : Bool) : Prop where
  packet : Has v j 18 (store x y z)
  clear : ∀ i, j+17<i → i<j+17+2*↑(ticks a) → v i=false
  flag : Has v (j+17+2*↑(ticks a)) 13 (mark r e)

variable {v : Row} {j : Int} {a : Nat} {x y z r e : Bool}

theorem Path.data (h : Path v j a x y z r e) :
    v (j+1)=x ∧ v (j+2)=y ∧ v (j+17)=true ∧ v (j+17+2*↑(ticks a))=r := by
  have b : ∀ x y z : Bool, (store x y z).testBit 1=x ∧
      (store x y z).testBit 2=y ∧ (store x y z).testBit 17=true := by decide +kernel
  have u := h.flag 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  exact ⟨(h.packet 1 (by decide)).symm.trans (b x y z).1,
    (h.packet 2 (by decide)).symm.trans (b x y z).2.1,
    (h.packet 17 (by decide)).symm.trans (b x y z).2.2,
    u.symm.trans (by cases r <;> cases e <;> decide)⟩

theorem length (a : Nat) : 981≤ticks a := by rw [ticks];omega

theorem blank (v : Row) (t : Nat) (j : Int)
    (h : ∀ i, j-↑t≤i → i≤j+↑t → v i=false) : run v t j=false := by
  induction t generalizing j with
  | zero => exact h j (by omega) (by omega)
  | succ t ih =>
    rw [run,step,ih _ (fun i u w => h i (by omega) (by omega)),
      ih _ (fun i u w => h i (by omega) (by omega)),
      ih _ (fun i u w => h i (by omega) (by omega))]
    rfl

/-- An input-independent three-site detector. The leftmost cell
comes on first, simultaneous with the right cell exactly on a hit. -/
theorem Path.first (h : Path v j a x y z r e) :
    let t := ticks a
    let c := j+17+↑t
    (∀ s<t-1, ∀ i, c-1≤i → i≤c+1 → run v s i=false) ∧
    run v (t-1) (c-1)=true ∧ run v (t-1) c=false ∧
    run v (t-1) (c+1)=r ∧ run v t c=(!r) := by
  have p := length a
  have left := HeadBoundary.clear (j:=j+17) (t:=ticks a-1) (x:=v) (by omega)
    (fun i lo hi => h.clear i lo (by omega))
  rw [h.data.2.2.1,h.clear _ (by omega) (by omega)] at left
  have right := HeadBoundary.clear (j:=j+17+2) (t:=ticks a-1) (x:=v) (by omega)
    (fun i lo hi => h.clear i (by omega) (by omega))
  rw [h.clear (j+17+2) (by omega) (by omega),
    show j+17+2+2*↑(ticks a-1:Nat)=j+17+2*↑(ticks a) by omega,h.data.2.2.2] at right
  have mid := HeadBoundary.clear (j:=j+17) (t:=ticks a) (x:=v) (by omega) h.clear
  rw [h.data.2.2.1,h.data.2.2.2] at mid
  dsimp only
  refine ⟨fun s hs i l g => blank _ _ _ (fun k u w => h.clear k (by omega) (by omega)),
    ?_,blank _ _ _ (fun k u w => h.clear k (by omega) (by omega)),?_,?_⟩
  · rwa [show j+17+↑(ticks a)-1=j+17+↑(ticks a-1:Nat) by omega]
  · rw [show j+17+↑(ticks a)+1=j+17+2+↑(ticks a-1:Nat) by omega,right]
    simp
  rw [mid]
  cases r <;> rfl

end Rule30.HeadCompare
