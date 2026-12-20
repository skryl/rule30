import Rule30.BobbinRelayShadowPort

/-!
Install the same adapter and blank suffix after any finite command chain.
The contact overrides, when requested in a copy, are restricted to that
finite prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow.Port
open RingScan Control Record
set_option Elab.async false

def machine (a b : Bool) (o : Program) (s : Tape) (n : Nat) : Tape :=
  fun i => if i<base n then Record.start a b o s i else link (i-base n)

def patch (a b : Bool) (o : Program) (s : Tape) (n : Nat) (u : Bool) (v : Tape) : Tape :=
  fun i => if i<base n then marked (Record.start a b o s) u v i
           else steps (machine a b o s n) 4 i

theorem tail (a b : Bool) (o : Program) (s : Tape) (n : Nat) :
    drop (machine a b o s n) (base n)=link := by
  funext i
  rw [drop,machine,if_neg (by omega),show base n+i-base n=i by omega]

theorem exterior (a b : Bool) (o : Program) (s : Tape) (n i : Nat) (hi : base n+9≤i) :
    machine a b o s n i=false := by
  rw [machine,if_neg (by omega),empty _ (by omega)]

theorem initial (a b : Bool) (o : Program) (s : Tape) (n i : Nat) (hi : i<base n) :
    steps (machine a b o s n) 4 i = steps (Record.start a b o s) 4 i :=
  through (n:=base n) (fun _ hj => if_pos hj) _ _ hi

theorem unaltered (a b : Bool) (o : Program) (s : Tape) (n : Nat) :
    patch a b o s n (a && b) s=steps (machine a b o s n) 4 := by
  funext i
  rw [patch,natural]
  split
  · exact (initial _ _ _ _ _ _ ‹_›).symm
  rfl

theorem beforeCut (a b : Bool) (o : Program) (s : Tape) (n : Nat) (u : Bool) (v : Tape) :
    aligned (patch a b o s n u v) (base n) (fold o u v n) := by
  have e (k i : Nat) (hi : i<base n) :
      passes (patch a b o s n u v) k i=passes (marked (Record.start a b o s) u v) k i := by
    induction k generalizing i with
    | zero => exact if_pos hi
    | succ k ih => exact same_prefix ih i hi
  intro j
  rw [before (e j.val)]
  exact chain _ _ _ _ _ _ _ j

theorem afterCut (a b : Bool) (o : Program) (s : Tape) (n : Nat) (u : Bool) (v : Tape) :
    drop (patch a b o s n u v) (base n)=steps link 4 := by
  have clear (i : Nat) (hi : i<base n) (lo : base n≤i+2*4) :
      machine a b o s n i=false :=
    (if_pos hi).trans (guard _ _ _ _ _ _ hi lo)
  have h := forward _ _ _ (by unfold base;omega) clear
  rw [tail] at h
  rw [← h]
  funext i
  exact if_neg (by omega : ¬ base n+i<base n)

theorem attached (a b : Bool) (o : Program) (s : Tape) (n : Nat) (u : Bool) (v : Tape) :
    Ready (passes (patch a b o s n u v) 4) (base n) (fold o u v n) := by
  have h := beforeCut a b o s n u v
  refine ⟨h ⟨4,by decide⟩,?_⟩
  rw [follows h 4 (by decide),afterCut,reverse_cancel]

theorem live (a b : Bool) (o : Program) (s : Tape) (n : Nat) :
    Ready (machine a b o s n) (base n) (fold o (a && b) s n) := by
  have h := attached a b o s n (a && b) s
  rwa [unaltered,reverse_cancel] at h

end Rule30.ForwardLoom.Bobbin.Relay.Shadow.Port
