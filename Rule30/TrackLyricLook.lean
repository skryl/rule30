import Rule30.PentaTollEastStrikeGridFifoBridge

/-! One cell per tick on a fixed periodic path. The idle addresses
are a finite table extracted from the common western stock alone.
A cone of ones would turn to zeros where a high must return one slot
later, so the finite search always succeeds. -/
namespace Rule30.TrackLyric.Look
open Penta.Toll.East.StrikeGrid
open Fifo
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 850

variable {x stock : Row}

def Shared (x stock : Row) := ∀k,LeftEq (run x (524288*k)) stock

theorem common (h : Sweep.Returns x) (e : LeftEq x stock) : Shared x stock := by
  intro k j l
  induction k with
  | zero => exact e j l
  | succ k ih => rw [←h k j l,ih]

theorem shield (h : Shared x stock) (k d : Nat) (e : d<524288) (j : Int) (l : j≤-524288) :
    run x (524288*k+d) j=run stock d j := by
  rw [run_add]
  apply light_cone
  intro i _ b
  exact h k i (by omega)

theorem gone (n : Nat) (j : Int) : run (fun _ => true) (n+1) j=false := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [run,step,ih,ih,ih]
    rfl

/-- During every phase the interval from −3B through −B has a low. -/
theorem low (hret : Sweep.Returns stock) (d : Nat) (l : d<524288) :
    ∃r : Nat,r<1048577 ∧ run stock d (-524288-r)=false := by
  apply Classical.byContradiction
  intro bad
  have a (j : Int) (e : -1572864≤j) (f : j≤-524288) : run stock d j=true := by
    cases z : run stock d j with
    | true => rfl
    | false =>
      exact False.elim (bad ⟨(-524288-j).toNat,by omega,by
        rwa [show -524288-↑(-524288-j).toNat=j by omega]⟩)
  have h : run (run stock d) 524288 (-1048576)=run (fun _ => true) 524288 (-1048576) :=
    light_cone (fun j i b => a j (by omega) (by omega))
  have s := shield (common hret (fun _ _ => rfl)) 1 d l (-1048576) (by decide)
  rw [←run_add,Nat.add_comm,show 524288=524288*1 by rfl] at h
  rw [Nat.mul_one] at s
  exact (by decide : true ≠ false) ((a (-1048576) (by decide) (by decide)).symm.trans
    (s.symm.trans (h.trans (gone 524287 _))))

def index (stock : Row) (d : Nat) : Nat :=
  ((List.range 1048577).find? fun r : Nat => !(run stock d (-524288-r))).getD 0

theorem found (hret : Sweep.Returns stock) (d : Nat) (l : d<524288) :
    index stock d<1048577 ∧ run stock d (-524288-index stock d)=false := by
  unfold index
  obtain ⟨r,e,f⟩ := low hret d l
  let p := fun r : Nat => !(run stock d (-524288-r))
  have h : ((List.range 1048577).find? p).isSome :=
    List.find?_isSome.mpr ⟨r,List.mem_range.mpr e,by simp [p,f]⟩
  obtain ⟨j,z⟩ := Option.isSome_iff_exists.mp h
  have a := List.find?_some z
  rw [z]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some z),by simpa [p] using a⟩

/-- The only varying argument to a lookup is the low nineteen bits of time. -/
def choose (stock : Row) (t : Nat) : Int :=
  if t%524288=69556 then -8 else -524288-index stock (t%524288)

def addresses (stock : Row) : Vector Int 524288 := Vector.ofFn fun r => choose stock r.val

def site (stock : Row) (t : Nat) := (addresses stock)[t%524288]'(Nat.mod_lt _ (by decide))

theorem lookup (stock : Row) (t : Nat) : site stock t=choose stock t := by
  simp [site,addresses,choose]

theorem periodic (stock : Row) (t : Nat) : site stock (t+524288)=site stock t := by
  simp [site]

theorem idle (hret : Sweep.Returns stock) (h : Shared x stock)
    (t : Nat) (z : t%524288≠69556) :
    run x t (site stock t)=false := by
  have e := Nat.mod_lt t (show 0<524288 by decide)
  have b := shield h (t/524288) (t%524288) e (-524288-index stock (t%524288)) (by omega)
  rw [Nat.div_add_mod] at b
  rw [lookup,choose,if_neg z,b]
  exact (found hret _ e).2

theorem pulse (x stock : Row) (hret : Sweep.Returns stock) (h : Shared x stock) (t : Nat) :
    run x t (site stock t)=true ↔ ∃k : Nat,t=524288*k+69556 ∧ run x t (-8)=true := by
  constructor
  · intro a
    by_cases z : t%524288=69556
    · rw [lookup,choose,if_pos z] at a
      exact ⟨t/524288,by omega,a⟩
    exact False.elim (Bool.false_ne_true ((idle hret h t z).symm.trans a))
  rintro ⟨k,rfl,q⟩
  rw [lookup,choose,if_pos (by omega)]
  exact q

end Rule30.TrackLyric.Look
