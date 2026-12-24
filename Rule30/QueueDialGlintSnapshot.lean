import Rule30.QueueDialGlintCommand

/-! For a pop every saved bit is already known. For an append only
the marked rays past the selected one need a fresh sample. This
short snapshot can still carry the whole remaining queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def extra (x : Row) (t z : Nat) : Mask := fun r => bank x r t=true ∧ z<r

def spare (b : Bool) (v : Word) :=
  if b then 3*v.length-1 else 3*v.length+1

variable (w : Word)

theorem implied (s z : Nat) (l : 0<s) (g : pick (seed w) s z) (r : Nat) (h : r≤z) :
    cell (seed w) s r = (cell (seed w) 0 r ^^ decide (r=z)) := by
  obtain ⟨a,b⟩ := (first ..).mp ((sparse w s z l).mp g)
  by_cases e : r=z
  · subst r
    rw [change,bne_iff_ne] at a
    rw [decide_eq_true rfl]
    exact (by decide : ∀x y : Bool,x≠y → x=(y ^^ true)) _ _ a
  have y := b r (by omega)
  rw [change,ne_eq,bne_iff_ne] at y
  rw [decide_eq_false e,Bool.xor_false];exact Classical.byContradiction y

theorem noExtra (n z r : Nat) (h : pick (seed w) (release (3*n) []) z) :
    ¬extra (seed w) (release (3*n) []) z r := by
  have e : release (3*n) []=2^(3*n+1)*(2*0+1) := by simp [release,body,Nat.pow_succ]
  rw [unique _ _ _ _ h (selected w _ _ _ e)]
  rintro ⟨g,l⟩
  obtain ⟨i,f,rfl⟩ := (positions ..).mp g
  have j : i<3*n+1 := by
    rw [e,show 2*0+1=1 from rfl,Nat.mul_one] at f
    exact Nat.lt_of_not_ge fun y => Nat.not_le.mpr f (Nat.pow_le_pow_right (by decide) y)
  have := Anchor.ordered w j;omega

theorem saved (n : Nat) (b : Bool) (v : Word) (z r : Nat)
    (g : pick (seed w) (release (3*n) (b::v)) z) :
    extra (seed w) (release (3*n) (b::v)) z r ↔
      ∃j,j<spare b v ∧ r=depth w (atHead n b+1+j) := by
  obtain ⟨k,h⟩ := index n b v
  obtain ⟨a,l⟩ := Orbit.liveBounds (3*n) b v
  have q := congrFun (rear w _ _ a l) r
  rw [extra,unique _ _ _ _ g (selected w _ _ _ h)]
  change (allRays (seed w) (release (3*n) (b::v)) r ∧ _) ↔ _
  rw [q,bundle,List.length_cons]
  constructor
  · rintro ⟨⟨i,f,rfl⟩,y⟩
    have d : atHead n b<i := by
      rcases Nat.lt_trichotomy (atHead n b) i with e|e|e
      · exact e
      · rw [e] at y;omega
      have := Anchor.ordered w e;omega
    refine ⟨i-(atHead n b+1),?_,by rw [show atHead n b+1+(i-(atHead n b+1))=i by omega]⟩
    cases b <;> simp [spare,atHead] at * <;> omega
  rintro ⟨j,e,rfl⟩
  refine ⟨⟨_,?_,rfl⟩,Anchor.ordered w (by omega)⟩
  cases b <;> simp [spare,atHead] at * <;> omega

theorem phase (s t i : Nat) (a : 0<s) (b : 0<t) (c : s≤2^i) (d : t≤2^i)
    (h : same (seed w) (bundle w i) s t) : s=t := by
  rcases Nat.lt_trichotomy s t with f|f|f
  · exact False.elim ((positive w s i).2.2 t f (by omega) h)
  · exact f
  exact False.elim ((positive w t i).2.2 s f (by omega) fun r g => (h r g).symm)

theorem distinguishes (n : Nat) (b c : Bool) (u v : Word) (e : u.length=v.length)
    (h : same (seed w) (allRays (seed w) (release (3*n) (b::u)))
      (release (3*n) (b::u)) (release (3*n) (c::v))) : b::u=c::v := by
  obtain ⟨a,l⟩ := Orbit.liveBounds (3*n) b u
  have d := (Orbit.liveBounds (3*n) c v).2
  rw [Pin.span,List.length_cons,←e] at d
  rw [rear w _ _ a l] at h
  have g := phase w (release (3*n) (b::u)) (release (3*n) (c::v)) _ (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
    (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) l d h
  rw [release,release] at g
  have f := Nat.mul_left_cancel (Nat.two_pow_pos _) g
  have k : body (b::u)=body (c::v) := by omega
  exact Pin.injective (by rw [Pin.seed,Pin.seed,k])

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
