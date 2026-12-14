import Rule30.PacketSpatial

/-!
The infinite diagonal program has a spatially periodic physical left
tail whenever its command sequence is eventually periodic. Different
initial register values on the same program require changing just
one site of the prepared row.
-/
namespace Rule30.Diagonal.Packets.Supply
open Sections
open Spatial (determines Repeats)
open Ground (right)

variable {p : Program} {m k : Nat} {x : Bool}

theorem inward_update (v : Tape) (x : Bool) :
    inward (updateTail x v) = inward v := by
  cases x with
  | true => rfl
  | false =>
    funext i
    change drop (undo (lower v)) 1 i = drop (undo v) 1 i
    rw [drop,drop,Nat.add_comm 1,undo]
    exact congrFun (left .complement (undo v)) (i+1)

def after (p : Program) (x : Bool) (k : Nat) := run (row p x) (330*k)

theorem suffix (p : Program) (x : Bool) (k : Nat) :
    readAt (after p x k) (-4-152*k) = inward (material p k) := by
  let r := after p x k
  have h := recover_read r (-2-152*k) 1
  rw [show -2-152*(k:Int)-2*↑(1:Nat) = -4-152*k by omega] at h
  change readAt r _ = _
  rw [← h,show readAt r (-2-152*k) = _ from at_row p x k,recover,recover,inward_update]

theorem restart {q : Program} {y : Bool} {l : Nat}
    (h : material p k = material q l)
    (i : Int) (hi : i ≤ -4-482*k) :
    right (row p x) (330*k) i =
      right (row q y) (330*l) (i+482*k-482*l) := by
  have e := (suffix p x k).trans ((congrArg inward h).trans (suffix q y l).symm)
  have a := read_equal e (i+↑(330*k:Nat)) (by omega)
  rw [show i+↑(330*k:Nat)-(-4-152*k)+(-4-152*l)=i+482*k-482*l+↑(330*l:Nat)
    by omega] at a
  exact a

theorem eventually (p : Program) (k m : Nat) (h : ∀ i, k≤i → p (i+m) = p i) :
    material p (k+m) = material p k := by
  have e (n j : Nat) (hj : k≤j) : approx p (j+m) n = approx p j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [approx,approx,h j hj,show j+m+1=j+1+m by omega,ih _ (by omega)]
  funext j
  rw [material,material,e _ k (by omega)]

theorem returns (x : Bool) (h : ∀ i, k≤i → p (i+m) = p i) :
    ∀ i ≤ -4-482*(↑(k+m:Nat):Int), right (row p x) (330*(k+m)) i =
      right (row p x) (330*k) (i+↑(482*m:Nat)) := by
  intro i hi
  have e := restart (x:=x) (y:=x) (eventually p k m h) i hi
  rwa [show i+482*↑(k+m:Nat)-482*k = i+↑(482*m:Nat) by omega] at e

theorem periodic_row (x : Bool) (pos : 0<m) (h : ∀ i, k≤i → p (i+m) = p i) :
    Repeats (row p x) (-4-482*↑(k+m:Nat)) (2^(2*(330*(k+m)))) :=
  (determines (by omega : 0<482*m) (by omega : 482*m+2*(330*k)≤2*(330*(k+m)))
    (returns x h)).repeats

theorem periodic_seed (x : Bool) (pos : 0<m) (h : ∀ i, k≤i → p (i+m) = p i) :
    Repeats (seed p x) (-6-482*↑(k+m:Nat)) (2^(2*(2+330*(k+m)))) := by
  apply Spatial.Determined.repeats
  apply determines (s:=2+330*k) (by omega : 0<482*m) (by omega)
  intro i hi
  have e := returns x h (i+2) (by omega)
  simp only [Ground.right,row,run_add] at e ⊢
  rwa [show i+2+↑(330*(k+m):Nat)=i+↑(2+330*(k+m):Nat) by omega,
       show i+2+↑(482*m:Nat)+↑(330*k:Nat)=i+↑(482*m:Nat)+↑(2+330*k:Nat) by omega] at e

theorem exterior (p : Program) (x : Bool) (i : Int) (hi : 2 ≤ i) :
    row p x i = false := by
  have a : ∀ j ≥ (0:Int), seed p x j = false := by
    intro j hj
    by_cases z : j=0
    · subst j
      change (data p x 0).2 = false
      rfl
    exact blank p x j (by omega)
  have b (j : Int) (hj : 1≤j) : run (seed p x) 1 j = false := by
    change localRule (seed p x (j-1)) (seed p x j) (seed p x (j+1)) = _
    rw [a _ (by omega),a _ (by omega),a _ (by omega)]
    rfl
  change localRule (run _ 1 (i-1)) (run _ 1 i) (run _ 1 (i+1)) = _
  rw [b _ (by omega),b _ (by omega),b _ (by omega)]
  rfl

theorem header (p : Program) (x : Bool) :
    row p x (-3) = true ∧ row p x (-2) = x ∧ guard (row p x) (-2) := by
  have h : At (pairAt (seed p x) 0) 2 p 0 x := orbit p x 0
  have e := h.here
  rw [Sweep.physical,Prod.mk.injEq] at e
  exact ⟨e.1,e.2,(active_iff (blank p x) 0 (by decide : 0<2)).mp h.active⟩

theorem substitute (p : Program) (x y : Bool) : row p y = Forward.put (row p x) (-2) y := by
  funext i
  rw [Forward.put]
  have a := header p y
  have b := header p x
  rcases a with ⟨a,f,a₁,a₂,a₃⟩
  rcases b with ⟨b,_,b₁,b₂,b₃⟩
  split
  · rename_i h;rw [h,f]
  have d : i ≤ -4 ∨ i = -3 ∨ i = -2+1 ∨ i = -2+2 ∨ i = -2+3 ∨ 2 ≤ i := by omega
  rcases d with h|h|h|h|h|h
  · have e := (suffix p y 0).trans (suffix p x 0).symm
    exact read_injective e i (by omega)
  · rw [h,a,b]
  · rw [h,a₁,b₁]
  · rw [h,a₂,b₂]
  · rw [h,a₃,b₃]
  · rw [exterior p x i h,exterior p y i h]

end Rule30.Diagonal.Packets.Supply
