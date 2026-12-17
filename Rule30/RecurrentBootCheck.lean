import Rule30.RecurrentBoot

/-! Four 97,331-tick finite cones, one for each assignment to two bits. -/
namespace Rule30.Recurrent.Range.Boot

-- Serialize the large integer reductions so the four cones do not
-- all occupy the kernel's working memory simultaneously.
set_option Elab.async false
set_option maxRecDepth 120000
set_option maxHeartbeats 100000000

theorem empty : reaches (pattern true true) 7487 (bits false false)=true := by
  decide +kernel

theorem right : reaches (pattern false true) 7487 (bits false true)=true := by
  decide +kernel

theorem leftOnly : reaches (pattern false true) 7487 (bits true false)=true := by
  decide +kernel

theorem both : reaches (pattern false true) 7487 (bits true true)=true := by
  decide +kernel

theorem ready (a b : Bool) :
    Ready (frame (small a b) 7487) (!(a || b)) true := by
  refine ⟨field (seed_left _ _) _, passed (seed_left _ _) (atStart a b _) ?_⟩
  cases a <;> cases b
  · exact empty
  · exact right
  · exact leftOnly
  · exact both

end Rule30.Recurrent.Range.Boot
