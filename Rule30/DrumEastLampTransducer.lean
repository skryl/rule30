import Rule30.DrumEastLampBranchGuard

/-! At a public fixed phase of one predetermined path the same marker
and two raw cells expose each new four-state result. The physical
reader inspects every tick and never receives this phase as input. -/
namespace Rule30.DrumEast.Lamp.Branch
open Stream.Reader (view)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def test (accept : Pair → Bool) (z : Row) := observes z && accept (z 76,z 81)
def tick (j : Nat) := 187427+188760*j

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j t : Nat)

theorem clock :
    observes (view (row (program fs s) a b tail) t)=true ↔ ∃j,t=tick j := by
  rw [classified]
  constructor
  · rintro ⟨i,l,q⟩
    rw [boundary] at q
    exact ⟨i/22,by unfold tick;omega⟩
  rintro ⟨i,rfl⟩
  exact ⟨22*i+21,by unfold tick;omega,(boundary ..).mpr (by omega)⟩

theorem pair :
    let z := view (row (program fs s) a b tail) (tick j)
    (z 76,z 81)=runState fs s a b (j+1) := by
  have h := picture (program fs s) a b tail (22*j+21) ((boundary ..).mpr (by omega))
  dsimp only at h ⊢
  rw [show 7247+8580*(22*j+21)=tick j by unfold tick;omega,
    show 22*j+21+1=22*(j+1) by omega,trajectory] at h
  exact Prod.ext h.2.1 h.2.2

/-- Uniformity over every sequence of transition tables, including
any fixed deterministic four-state automaton. The predicate is local
and takes no time or program argument. -/
theorem accepts (accept : Pair → Bool) :
    test accept (view (row (program fs s) a b tail) t)=true ↔
      ∃j,t=tick j ∧ accept (runState fs s a b (j+1))=true := by
  rw [test,Bool.and_eq_true,clock]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,rfl,by rwa [pair] at h⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨⟨i,rfl⟩,by rw [pair,h]⟩

theorem classifiedPair (u v : Bool) :
    test (fun q => q==(u,v)) (view (row (program fs s) a b tail) t)=true ↔
      ∃j,t=tick j ∧ runState fs s a b (j+1)=(u,v) := by
  rw [accepts]
  simp only [beq_iff_eq]

/-! A mixed-rank example. Ones increment a two-bit counter and zeros
reset it. A hit is exactly a nonempty terminal run of ones of length
three modulo four. -/
def increment (x y : Bool) : Pair := (!x,xor x y)
def reset : Transition := fun d x y => if d then increment x y else (false,false)
def residue (q : Pair) := q.1.toNat+2*q.2.toNat

def suffixLength (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => if s j then suffixLength s j+1 else 0

theorem mixedExample :
    (∀x y u v,reset true x y=reset true u v → (x,y)=(u,v)) ∧
    (∀x y,reset false x y=(false,false)) := by decide +kernel

theorem counter :
    residue (runState (fun _ => reset) s false false j)=suffixLength s j%4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [runState,suffixLength,reset]
    cases s j
    · rfl
    rw [if_pos rfl,if_pos rfl,Nat.add_mod,← ih]
    exact (show ∀x y,residue (increment x y)=(residue (x,y)+1%4)%4 by decide) _ _

theorem countHits :
    test (fun q => q.1 && q.2)
      (view (row (program (fun _ => reset) s) false false tail) t)=true ↔
      ∃j,t=tick j ∧ suffixLength s (j+1)%4=3 := by
  rw [accepts]
  have c (q : Pair) : (q.1 && q.2)=true ↔ residue q=3 := by
    rcases q with ⟨x,y⟩
    cases x <;> cases y <;> decide
  simp only [c,counter]

end Rule30.DrumEast.Lamp.Branch
