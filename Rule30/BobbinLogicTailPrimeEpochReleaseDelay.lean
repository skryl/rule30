import Rule30.BobbinLogicTailPrimeEpochReleaseParity

/-!
At a distance of at least 2j from the release boundary the succeeding
j ticks cannot depend on further boundary inputs. The signs may
change from one operation to the next, while the chosen parity of
operation times works throughout the interval on one unchanged row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {α : Type} {s : Tape} {n k j : Nat}

theorem rawDelay (x : Tape) (m t : Nat) (l : 2*j≤n) :
    data (RingScan.row x) m (t+j) n=fillTrace (after j) (data (RingScan.row x) m t) n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    obtain ⟨i,rfl⟩ : ∃i, n=i+2 := ⟨n-2,by omega⟩
    have q : data (RingScan.row x) m (t+j+1) (i+2)=
        (data (RingScan.row x) m (t+j) (i+2) ^^
          (data (RingScan.row x) m (t+j) (i+1) || data (RingScan.row x) m (t+j) i)) :=
      rawRead x m (t+j) i true
    rw [←Nat.add_assoc,q,after,fillTrace,fill,push,ih (by omega : 2*j≤i+2),
      ih (by omega : 2*j≤i+1),ih (by omega : 2*j≤i)]

theorem advance (v : α → Bool) (u : Tally.Program α) (r : Formula α) (s : Tape)
    (l : 2*j≤n) :
    let i := index v u r
    data (board v u r s) (boundary u r) (tick i+j) n=continued (after j) i (r.eval v) s n := by
  intro i
  rw [board,rawDelay _ _ _ l,←board,output];rfl

theorem Hit.timed (h : Hit s k n) (u : Tally.Program α) (r : Formula α) (i : Nat) (b : Bool) :
    ∃e : Bool,∀g : Nat,
      let j := e.toNat+2*g
      2*j≤n → ∃ (a p c l : Bool) (m : Bool → Bool),
        ∀ (v : α → Bool) (w d y : Bool) (z : Tape),
        Tally.total v u=branch i k w → r.eval v=b →
        let x := board v u r (attach s n d y z)
        let t := tick (index v u r)+j
        let f := data x (boundary u r)
        f t n=(w ^^ l) ∧ f t (n+1)=(d ^^ m w) ∧
        f (t+1) (n+2)=(y ^^ signed a p c w d) := by
  obtain ⟨e,q⟩ := h.drive (offset (Initial.program u r)+i) b
  refine ⟨e,?_⟩
  intro g j L
  obtain ⟨a,p,c,l,m,f⟩ := q g
  refine ⟨a,p,c,l,m,?_⟩
  intro v w d y z h₁ h₂
  have t : index v u r=branch (offset (Initial.program u r)+i) k w := by
    rw [index,h₁,branch,branch,Nat.add_assoc]
  dsimp only
  rw [advance _ _ _ _ L,advance _ _ _ _ (by omega : 2*j≤n+1),
    Nat.add_assoc (tick _),advance _ _ _ _ (by omega : 2*(j+1)≤n+2),t,h₂]
  exact f w d y z

theorem persistent (h : Hit s k n) (r : Formula α) :
    ∃e : Bool,∀g : Nat,
      let j := e.toNat+2*g
      2*j≤n → ∃ (a p c l : Bool) (m : Bool → Bool),
        ∀ (v : α → Bool) (d y : Bool) (z : Tape),
        let u := scale r k
        let x := board v u .zero (attach s n d y z)
        let t := tick (index v u .zero)+j
        let f := data x (boundary u .zero)
        f t n=(r.eval v ^^ l) ∧ f t (n+1)=(d ^^ m (r.eval v)) ∧
        f (t+1) (n+2)=(y ^^ signed a p c (r.eval v) d) := by
  obtain ⟨e,q⟩ := h.timed (scale r k) .zero 0 false
  refine ⟨e,?_⟩
  intro g j L
  obtain ⟨a,p,c,l,m,f⟩ := q g L
  exact ⟨a,p,c,l,m,fun v d y z => f v (r.eval v) d y z (binary v r k) rfl⟩

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
