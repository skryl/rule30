import Rule30.QuickIslandsSignalOnly
import Rule30.QuickIslandsGrovePorts

/-! The ten-phase tag system has a physical stream of replies,
including an explicit zero after each unmarked test. -/
namespace Rule30.Quick.Islands.Signal
open Grove (Layout Data coded fire)

def orbit (D : Layout) (d : Nat) (w : Data) :=
  run ((Grove.code D).row (Grove.input d w))

theorem active (D : Layout) (d : Nat) (w : Data) :
    State (rail (D.plan (coded d w)) 0) false ((Grove.code D).row (Grove.input d w)) := by
  rw [Grove.install,D.same_row]
  exact placed _ _

theorem notified (D : Layout) (d : Nat) (w : Data) (t : Nat) :
    announced (orbit D d w) t=true ↔
      ∃ i<w.length,Grove.cell w i=.test ∧ t+4=fire D d w i := by
  rw [orbit,parse (normal (active D d w))]
  constructor
  · rintro ⟨k,h,rfl⟩
    obtain ⟨i,a,b,rfl⟩ := (Grove.enabled D d w k).mp h
    exact ⟨_,a,b,(Grove.date_test _ _ _ _).symm⟩
  rintro ⟨i,a,b,e⟩
  rw [Grove.date_test] at e
  exact ⟨_,(Grove.enabled _ _ _ _).mpr ⟨_,a,b,rfl⟩,by omega⟩

theorem alarm (D : Layout) (d : Nat) (w : Data) (t : Nat) :
    hit (orbit D d w) t=true ↔ ∃ i,Grove.hit w i ∧ t+4=fire D d w i := by
  rw [orbit,physical_hit (active D d w),Grove.install,Grove.observe]

theorem reply_value (D : Layout) (d : Nat) (w : Data) {t i : Nat}
    (a : i<w.length) (b : Grove.cell w i=.test) (e : t+4=fire D d w i) :
    orbit D d w (t+5) 1=true ↔ Grove.hit w i := by
  have m := (same_hit (normal (active D d w)) t).trans (physical_hit (active D d w) t)
  have n := (notified D d w t).mpr ⟨_,a,b,e⟩
  unfold orbit at n ⊢
  simp only [message,n,true_and] at m
  rw [Grove.install,e,Grove.exact_trial] at m
  rw [Grove.install]
  exact m

theorem negative (D : Layout) (d : Nat) (w : Data) (t : Nat) :
    message (orbit D d w) t false ↔ ∃ i,Grove.miss w i ∧ t+4=fire D d w i := by
  rw [message,notified]
  constructor
  · rintro ⟨⟨i,a,b,e⟩,f⟩
    have p := reply_value D d w a b e
    have l : Grove.distance w i%10≠5 := by
      intro q
      have := p.mpr ⟨a,b,q⟩
      simp [f] at this
    have := Grove.residue w i
    exact ⟨i,⟨a,b,by omega⟩,e⟩
  rintro ⟨i,⟨a,b,c⟩,e⟩
  refine ⟨⟨_,a,b,e⟩,Bool.eq_false_iff.mpr ?_⟩
  intro y
  have z := ((reply_value D d w a b e).mp y).2.2
  omega

theorem compare_pairs (D : Layout) (d : Nat) (x : Grove.Pairs) (t : Nat) (b : Bool) :
    message (run (Grove.start D d x)) t b ↔
      ∃ i<x.length,Grove.oddSoFar x (i+1)=b ∧ t+4=Grove.date D d x i := by
  change message (orbit D d (Grove.data x)) t b ↔ _
  cases b
  · rw [negative]
    constructor
    · rintro ⟨j,h,e⟩
      obtain ⟨i,l,rfl,a⟩ := (Grove.paired_miss _ _).mp h
      exact ⟨i,l,a,e⟩
    rintro ⟨i,l,a,e⟩
    exact ⟨_,(Grove.paired_miss _ _).mpr ⟨i,l,rfl,a⟩,e⟩
  rw [orbit,same_hit (normal (active D d _)),physical_hit (active D d _)]
  exact Grove.stream _ _ _ _

theorem tag_correct (D : Layout) (d : Nat) (w : Data) :
    (∃ t,message (orbit D d w) t true) ↔
      Halts CTS.next Grove.target.marked (CTS.initial Grove.machine (Grove.input d w)) := by
  rw [orbit,either_column (active D d w),Grove.install,Grove.eventual]

end Rule30.Quick.Islands.Signal
