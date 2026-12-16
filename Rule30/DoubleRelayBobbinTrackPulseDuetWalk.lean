import Rule30.DoubleRelayBobbinTrackPulseDuetSource

/-! Transfer the actual binary walk, including its data-dependent
first append date. At the append time the write mask is the opposite
of the bit later read by the moving head. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
open Penta
set_option Elab.async false
variable {x : Row} {a : Bool} {d : Nat}

theorem first (g : loaded a x d) : scene x d 0 0=a :=
  (start g) 0 (by change 0<2;decide)

theorem prior (g : loaded a x d) : scene x d (second a) 1=(!a) := by
  cases a <;> rw [polarity g _ _ (by decide) (by decide) (by decide)] <;> rfl

theorem mask (g : loaded a x d) : scene x d (written a) 2=(!a) := by
  cases a <;> rw [polarity g _ _ (by decide) (by decide) (by decide)] <;> rfl

theorem next (g : loaded a x d) :
    visit x d 1=⟨if a then 3 else 2,second a⟩ := by
  change Needle.advance program (scene x d) 0 ⟨2,0⟩=_
  unfold Needle.advance Needle.write Needle.head
  dsimp only
  rw [first g]
  cases a
  · rfl
  change (⟨3,16+(0+((if true=scene x d (written true) 2 then 0 else 4)+0))⟩ :
    Needle.Stamp)=_
  rw [mask g]
  rfl

theorem finish (g : loaded a x d) : visit x d 2=⟨3,36⟩ := by
  change Needle.advance program (scene x d) 1 (visit x d 1)=_
  rw [next g]
  unfold Needle.advance Needle.write Needle.head
  dsimp only
  rw [prior g]
  cases a
  · change (⟨3,32+(0+((if false=scene x d (written false) 2 then 0 else 4)+0))⟩ :
      Needle.Stamp)=_
    rw [mask g]
    rfl
  rfl

theorem reads (g : loaded a x d) (i : Fin 3) :
    Needle.head (scene x d) i.val (visit x d i.val)=(stream a i.val).head?.getD false := by
  rcases i with ⟨_|_|_|i,h⟩
  · exact first g
  · simp only [Needle.head,next g,(issued a).2.1]
    exact prior g
  · simp only [Needle.head,finish g,(issued a).2.2]
    rw [polarity g 36 2 (by decide) (by decide) (by decide)]
    cases a <;> rfl
  omega

theorem append (g : loaded a x d) :
    let i := if a then 0 else 1
    Needle.write program (scene x d) i (visit x d i)=[a] ∧
    (visit x d i).date<written a ∧ written a=Needle.due i (visit x d (i+1)).extent ∧
    written a<(visit x d (i+1)).date ∧ scene x d (written a) 2=(!a) := by
  intro i
  have j : i<3 := by unfold i; split <;> decide
  have h := reads g ⟨i,j⟩
  change Needle.head (scene x d) i (visit x d i)=(stream a i).head?.getD false at h
  rw [Needle.write,h,mask g]
  dsimp [i]
  cases a
  · simp only [Bool.false_eq_true, if_false, Nat.reduceAdd, next g, finish g]
    decide +kernel
  simp only [if_true,Nat.zero_add,next g,show visit x d 0=⟨2,0⟩ by rfl]
  decide +kernel

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
