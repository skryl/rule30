import Rule30.Locality
import Rule30.PacketSpatialEncode
import Rule30.TwoFeedbackFive

/-! The western controller can load one slot for any instruction.
All controller tapes are physical rows, including the initial packet.
An eventually periodic program gives an Encoding as soon as we prove
the western supply returns on each slot, even if that packet changes. -/
namespace Rule30.Penta.Toll.East.StrikeGrid
open Routing.Op (LeftEq Pins)
open Two.Feedback.Five (State Held packet)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

structure Controller (α : Type) where
  load : α → Row → Row
  same : ∀ (a : α) {x y : Row} {n : Nat}, Pins x n y → Pins (load a x) (524288+n) (load a y)

namespace Controller
variable {α : Type} (c : Controller α)

def build (c : Controller α) (p : Nat → α) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => c.load (p n) (build c p (n+1) k)

def supply (p : Nat → α) (n : Nat) : Row := fun j =>
  if j<0 then build c p n ((-j).toNat/524288+1) j else false

def row (p : Nat → α) (s : State) (u : List Bool) : Row := fun j =>
  if j<0 then supply c p 0 j else if j<8 then (packet s).testBit j.toNat
  else u[(j-8).toNat]?.getD false

theorem stable (p : Nat → α) (n u v k : Nat) (a : k≤u) (b : k≤v) :
    Pins (build c p n u) (524288*k) (build c p n v) := by
  induction k generalizing n u v with
  | zero => intro j g h;simp at g;omega
  | succ k ih =>
    cases u with
    | zero => omega
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        rw [build,build,show 524288*(k+1)=524288+524288*k by omega]
        exact c.same _ (ih (n+1) u v (by omega) (by omega))

theorem stock (p : Nat → α) (n k : Nat) : Pins (supply c p n) (524288*k) (build c p n k) := by
  intro j l u
  rw [supply,if_pos u]
  exact stable c p n ((-j).toNat/524288+1) k (min ((-j).toNat/524288+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem assembled (p : Nat → α) (n : Nat) :
    LeftEq (supply c p n) (c.load (p n) (supply c p (n+1))) := by
  intro j u
  rw [supply,if_pos u,build]
  exact (c.same (p n) (stock c p (n+1) ((-j).toNat/524288)) j (by omega) u).symm

theorem seed (p : Nat → α) (s : State) (u : List Bool) :
    Held (row c p s u) (supply c p 0) s := by
  constructor
  · intro j l;rw [row,if_pos l]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]

variable {p : Nat → α} {n r : Nat} {s : State}

/-- Simulate a single slot using only its own western instruction. The
right half may be truncated beyond the chosen observation cone. -/
def splice (a : α) (r : Row) : Row := fun j =>
  if j<0 then c.load a (fun _ => false) j else r j

theorem spliced {x r : Row} {i : Int} {t : Nat}
    (west : LeftEq x (c.supply p n)) (east : ∀j, 0≤j → j≤i+t → x j=r j)
    (inside : -524288≤i-t) :
    run x t i=run (c.splice (p n) r) t i := by
  apply light_cone
  intro j l u
  by_cases h : j<0
  · rw [splice,if_pos h,west _ h]
    exact c.stock p n 1 j (by omega) h
  rw [splice,if_neg h]
  exact east _ (by omega) u

/-- At the next slot boundary the exact right half is recovered. This
permits arbitrary repeated cuts without constructing a long west. -/
theorem nextEast {x : Row} (west : LeftEq x (c.supply p n)) (i : Int) (l : 0≤i) :
    run x 524288 i=run (c.splice (p n) x) 524288 i :=
  c.spliced west (fun _ _ _ => rfl) (by omega)

/-- Every sample in a truncated, slot-by-slot replay agrees with
the original orbit when its whole cone fits the retained prefix.
At slot k the right half may end 524288*k cells earlier than at
startup. Nothing is required of the omitted eastern cells. -/
theorem serial {x : Row} {f : Nat → Row} {bound k t : Nat} {i : Int}
    (west : ∀m, LeftEq (run x (524288*m)) (c.supply p m))
    (initial : ∀j : Int, 0≤j → j<bound → x j=f 0 j)
    (carry : ∀m, ∀j : Int, 0≤j → j+↑(524288*(m+1):Nat)<bound →
      f (m+1) j=run (c.splice (p m) (f m)) 524288 j)
    (left : -524288≤i-t) (inside : i+t+↑(524288*k:Nat)<bound) :
    run x (524288*k+t) i=run (c.splice (p k) (f k)) t i := by
  have aligned (m : Nat) : ∀j : Int, 0≤j → j+↑(524288*m:Nat)<bound →
      run x (524288*m) j=f m j := by
    induction m with
    | zero =>
      intro j l u
      exact initial j l (by omega)
    | succ m ih =>
      intro j l u
      rw [Nat.mul_succ,run_add,carry m j l u]
      apply c.spliced (west m) _ (by omega)
      exact fun z a b => ih z a (by omega)
  rw [run_add]
  apply c.spliced (west k) _ left
  exact fun z a b => aligned k z a (by omega)

def Repeats (p : Nat → α) (n r : Nat) := 0<r ∧ ∀i,n≤i → p (i+r)=p i

def install (p : Nat → α) (n r : Nat) (s : State) : Encoding :=
  let base := fun m => Diagonal.Packets.Spatial.encode (row c p s []) (524288*(n+r))
    (1048576*(n+r)) (8+m) (row c p s)
  {base 0 with data := fun w => (base w.length).data w}

theorem shared (h : Repeats p n r) : supply c p (n+r)=supply c p n := by
  have e (k i : Nat) (l : n≤i) : build c p (i+r) k=build c p i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,h.2 i l,show i+r+1=i+1+r by omega,ih _ (by omega)]
  funext j
  rw [supply,supply,e _ _ (by omega)]

def Returns (p : Nat → α) (s : State) :=
  ∀k, LeftEq (run (row c p s []) (524288*k)) (supply c p k)

theorem returned (h : Repeats p n r) (v : c.Returns p s)
    (j : Int) (l : j≤ -1-↑(524288*(n+r):Nat)) :
    right (row c p s []) (524288*(n+r)) j=
      right (row c p s []) (524288*n) (j+↑(524288*r:Nat)) := by
  let i := j+↑(524288*(n+r):Nat)
  have a := v (n+r) i (by unfold i;omega)
  have b := v n i (by unfold i;omega)
  rw [shared c h] at a
  rw [right,right,show j+↑(524288*(n+r):Nat)=i by unfold i;omega,
    show j+↑(524288*r:Nat)+↑(524288*n:Nat)=i by unfold i;omega]
  exact a.trans b.symm

theorem determined (h : Repeats p n r) (v : c.Returns p s) :
    Determined (row c p s []) (-1-↑(524288*(n+r):Nat)) (1048576*(n+r)) := by
  have q := h.1
  rw [show 1048576*(n+r)=2*(524288*(n+r)) by omega]
  exact determines (d:=524288*r) (s:=524288*n) (by omega) (by omega) (returned c h v)

theorem built (h : Repeats p n r) (v : c.Returns p s) (u : List Bool) :
    (install c p n r s).row u=row c p s u := by
  apply (determined c h v).encoded (m:=8+u.length) (f:=row c p s)
  · intro j l
    rw [row,row,if_pos l,if_pos l]
  intro j l
  rw [row,if_neg (by omega),if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

end Controller
end Rule30.Penta.Toll.East.StrikeGrid
