import Rule30.QuickLibraryRankRead

/-!
A fixed thirteen-cell comparison. The point moves five ordinary
sites west every eight ticks. A disagreement at the launch remains
at the same right-moving address throughout the comparison.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier Packet

def ray (j : Int) (k : Nat) (d : Distance) := Courier.edge (j-65) k-↑d.val

def alert (x : Row) (j : Int) (k : Nat) (d : Distance) :=
  moving x (40+8*k) (ray j k d) ^^ nominal d

def flag (x : Row) (j r : Int) :=
  moving x (contact j r) r ^^ nominal (residue j r)

def First (x : Row) (j r : Int) :=
  (∀ k<hops j r, ∀ d, alert x j k d=false) ∧
  (∀ d<residue j r, alert x j (hops j r) d=false) ∧
  alert x j (hops j r) (residue j r)=true

def datesFor (j r : Int) (i l b : Bool) :=
  plan (residue j r) (steering j r i l) (value j r i l b)

def front (x : Row) (j r : Int) := moving x (contact j r)

variable {x y : Row} {r j : Int} {i l b : Bool}

theorem site (j : Int) (k : Nat) (d : Distance) :
    ray j k d+↑(40+8*k:Nat)=j-25-5*↑k-↑d.val := by
  unfold ray Courier.edge
  omega

theorem compare_at (le : r≤j-65) :
    alert x j (hops j r) (residue j r)=flag x j r := by
  rw [alert,ray,←Courier.split le]
  rfl

private theorem clean {u : Nat} {v : Int} {q : Bool} (h : Courier.Ready x u v q b) (d : Distance) :
    x (v-↑d.val)=nominal d := by
  by_cases f : d.val=0
  · have lo (q : Bool) : 0<Courier.width q := by decide +revert
    have w := h.head 0 (lo q)
    have hit (q b : Bool) : (Courier.word q b).testBit 0=(0x10e07 : Nat).testBit (16-0) := by
      decide +revert +kernel
    rw [hit] at w
    simpa [nominal,f] using w.symm
  have z : Has x (v-↑(16:Nat)) 16 0xe07 := floor h.aligned h.clear (by decide +kernel)
  have tab (d : Distance) (g : d.val≠0) :
      (0xe07 : Nat).testBit (16-d.val)=nominal d := by decide +revert +kernel
  rw [←tab d f,z _ (by omega),show v-↑(16:Nat)+↑(16-d.val:Nat)=v-↑d.val by omega]

theorem blank (a : Seal.phase 0 j=64) (i l b : Bool) (k : Nat) (d : Distance) :
    moving (Courier.seed j i l b) (40+8*k) (ray j k d)=nominal d := by
  rw [moving_add]
  exact clean ((Courier.loaded a i l b).start.go k) d

theorem signal (p : Program x j r i l b) :
    flag x j r=(x r ^^ Courier.seed j i l b r) := by
  have z := blank p.1 i l b (hops j r) (residue j r)
  rw [ray,←Courier.split p.2.1] at z
  unfold flag contact
  rw [←z]
  suffices h : ∀ t, (moving x t r ^^ moving (Courier.seed j i l b) t r)=(x r ^^ Courier.seed j i l b r) from h _
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [moving_step,moving_step,above p.2.2 t (r+1) (by omega),above p.2.2 t (r+2) (by omega),←ih]
    have e (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by decide +revert
    exact e _ _ _

theorem detect (a : Seal.phase 0 j=64) (le : r≤j-65)
    (z : Rightmost (Courier.seed j i l b) x r) : First x j r := by
  have p : Program x j r i l b := ⟨a,le,fun v hv => (z.2 v hv).symm⟩
  have earlier (k : Nat) (d : Distance) (e : r<ray j k d) : alert x j k d=false := by
    rw [alert,above p.2.2 _ _ e,blank a i l b]
    simp
  have f := Courier.split le
  refine ⟨fun k hk d => earlier _ _ ?_,fun d hd => earlier _ _ ?_,?_⟩
  · unfold ray
    unfold Courier.edge at *
    omega
  · unfold ray
    have hd' : d.val<(residue j r).val := hd
    omega
  rw [compare_at le,signal p]
  have hit := z.1
  cases h : x r <;> cases g : Courier.seed j i l b r <;> simp [g,h] at hit ⊢

theorem read (p : Program x j r i l b) (far : 108≤hops j r) :
    let z := front x j r
    let t := datesFor j r i l b
    Writes z r (residue j r) t ∧ ∀ g k, Recalls z r t g k := by
  have h := p.wide _ far
  exact ⟨write h (Courier.split p.2.1),recall h (Courier.split p.2.1)⟩

theorem address (p : Program x j r i l b) (far : 108≤hops j r) :
    (data (front x j r) r (datesFor j r i l b).loadAt).1.1=flag x j r :=
  (read p far).1.1

end Rule30.Quick.Seven.Library.Rank
