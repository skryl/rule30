import Rule30.CouplerStripeSelectBankVoteEastBridgeWire
import Rule30.CouplerStripeSelectBankVoteBounceFill

/-! One common comparison word for any finite interval
and receiver tick. The first differing delivered bit is precisely
the first high in that interval. The comparison word depends only
on the sites strictly east of the sender, once dates are fixed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Before (x y : Row) (j : Nat) (p : Point) (n : Nat) :=
  ∀i : Nat,i<n → output x j p i=output y j p i

def Diff (x y : Row) (j : Nat) (p : Point) (n : Nat) :=
  Before x y j p n ∧ output x j p n≠output y j p n

def Reference (y x : Row) (p : Point) (t n : Nat) :=
  Shared (Depth.slot p.slot+1) y x ∧ ∀i : Nat,i≤n → right y t (place p i)=false

variable {x y z : Row} {j n i t : Nat} {p q : Point}

theorem reference (x : Row) (p : Point) (t n : Nat) :
    ∃y,Flow.Patch y x (Depth.slot p.slot) (n+1) ∧ Reference y x p t n := by
  obtain ⟨y,f,v⟩ := Bounce.place x (fun _ => false) t (Depth.slot p.slot) (n+1)
  refine ⟨y,f,Flow.outside f,?_⟩
  intro i l
  exact v _ (by unfold place Flow.site;omega) (by unfold place Flow.site;omega)

theorem before (h : Shared (Depth.slot p.slot+1) x y) (j n : Nat) :
    Before x y j p n ↔ Shared (place p n+1) x y := by
  constructor
  · induction n with
    | zero =>
      intro _
      simpa [place,Flow.site] using h
    | succ n ih =>
      intro f
      have e := ih (fun i l => f i (by omega))
      have z := Rise.wider e ((sameOutput e j 0).mp (f n (by omega)))
      rwa [show place p (n+1)=place p n-1 from Flow.nextSite _ _]
  intro e i l
  exact Flow.equalOutput e _ _ _ (by unfold place Flow.site;omega)

theorem blankPrefix (h : Reference y x p t n) (j : Nat) (l : i≤n) :
    Before x y j p i ↔ ∀m : Nat,m<i → right x t (place p m)=false := by
  have e : Shared (Depth.slot p.slot+1) x y := fun r b => (h.1 r b).symm
  constructor
  · intro z m b
    have f := (before e j i).mp z
    exact (f.after t _ (by rw [level,level];omega)).trans (h.2 _ (by omega))
  intro z
  apply (before e j i).mpr
  induction i with
  | zero => simpa [place,Flow.site] using e
  | succ i ih =>
    have g := ih (by omega) (fun m v => z m (by omega))
    have b := (z i (by omega)).trans (h.2 i (by omega)).symm
    have w := Rise.wider g b
    rwa [show place p (i+1)=place p i-1 from Flow.nextSite _ _]

theorem difference (h : Reference y x p t n) (j : Nat) (l : i≤n) :
    Diff x y j p i ↔
      (∀m : Nat,m<i → right x t (place p m)=false) ∧ right x t (place p i)=true := by
  have e : Shared (Depth.slot p.slot+1) x y := fun r b => (h.1 r b).symm
  constructor
  · rintro ⟨z,b⟩
    refine ⟨(blankPrefix h j l).mp z,?_⟩
    have g := (before e j i).mp z
    have w := mt (sameOutput g j t).mpr b
    simpa [h.2 _ l] using w
  rintro ⟨z,b⟩
  have f := (blankPrefix h j l).mpr z
  refine ⟨f,?_⟩
  intro u
  have w := (sameOutput ((before e j i).mp f) j t).mp u
  rw [b,h.2 _ l] at w
  contradiction

theorem compare (a : Hit x j p q n) (h : Reference y x p q.tick n) :
    Diff x y j p n :=
  (difference h j (Nat.le_refl n)).mpr ⟨fun _ l => clear a l,high a⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
