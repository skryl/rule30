import Rule30.TrackFlagRecallWindow

/-! No information from earlier blocks is required. Feed the
selected windows of one block to the original packet checker,
starting with its empty registers. -/
namespace Rule30.TrackPairRead.Recall
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (body)
open TrackFlag.Slate
open TrackFlag.Slate.Registers (Buffer image fresh pushed push)
open TrackFlag.Glide (P)
open Solo (Stamp view)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {p : CTS.Program} {a i : Nat} {w : Word}

def action (s : Buffer p) : Option Bool → Buffer p × Bool
  | none => (s,false)
  | some b => push s b

def stored (p : CTS.Program) (read : Nat → Option Bool) (a : Nat) : Nat → Buffer p
  | 0 => fresh p
  | i+1 => (action (stored p read a i) (read (a+i))).1

def emit (p : CTS.Program) (read : Nat → Option Bool) (a i : Nat) :=
  (action (stored p read a i) (read (a+i))).2

theorem agree {f g : Nat → Option Bool} (h : ∀j,j<i → f (a+j)=g (a+j)) :
    stored p f a i=stored p g a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stored,stored,h _ (by omega),ih (fun _ l => h _ (by omega))]

theorem localEmit {f g : Nat → Option Bool} (h : ∀j,j≤i → f (a+j)=g (a+j)) :
    emit p f a i=emit p g a i := by
  rw [emit,emit,h _ (Nat.le_refl _),agree (fun _ l => h _ (by omega))]

theorem checked {f : Nat → Option Bool} {n x : Nat} (d : 0<n) (l : i<span n)
    (h : ∀j,j<span n → f (a+j)=some (wire n x j)) :
    emit p f a i=true ↔ i+1=span n ∧ accepts p n x := by
  have c : channel n x (fun j => image (stored p f a j)) (emit p f a) := by
    intro j k
    dsimp only
    rw [emit,stored,h j k]
    exact (pushed _ _).symm
  exact received c rfl d i l

theorem exact (s : Stamp p) (w : Word) (g : block (P p) a) (l : i<width a) :
    emit p (trial p (view p ((Queue.code p).row w))) a i=alarm p (P p) w (a+i) := by
  obtain ⟨_,_,_,m,_,_⟩ := stable g l
  by_cases h : ask a=body w
  · apply Bool.eq_iff_iff.mpr
    rw [event p g h l]
    apply checked (positive a) l
    intro j k
    obtain ⟨u,_,_,k',d,_⟩ := stable g (i:=j) k
    rw [delivered s,if_pos (show matchAt (P p) w (a+j) from ⟨u,k'.trans h⟩),d]
  have z : ¬matchAt (P p) w (a+i) := fun b => h (m.symm.trans b.2)
  rw [emit,delivered s,if_neg z,alarm,send,if_neg z]
  rfl

end Rule30.TrackPairRead.Recall
