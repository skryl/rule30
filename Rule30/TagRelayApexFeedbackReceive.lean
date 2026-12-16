import Rule30.TagRelayApexFeedbackFlight
import Rule30.TagRelayApexLossDetect

/-! One rolling detector, including for an ordinary visit to phase six. No label exclusions or source assumptions. -/
namespace Rule30.TagRelay.Apex.Feedback
open Sustain (arriving Faults)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Guardian (Mode pass nick blank)
open Fixed (tone)

def profile (i : Nibble) (a : Mode) (t : Nat) :=
  if arriving i a=5 ∧ decide (a=.nick)=true then Loss.missed t else tone (arriving i a) t

namespace Loop

variable (L : Loop) {x : Row} {i : Nibble} {t : Nat}

private theorem path (g : L.Prepared x i) (a : Mode) (l : t≤2161+9*distance L.k) :
    (if t<2066 then run x t else run (Guardian.clear a (run x 2066)) (t-2066)) sensor=
      profile i a t := by
  have z := L.launch g
  have d := Beacon.hears (r:=reader) (y:=L.finish.west (carry L.k L.tape)) z (far L.k) l
  by_cases u : i=5
  · subst i
    cases a
    · rw [pass,←run_add]
      split
      · exact d
      rw [show 2066+(t-2066)=t by omega]
      exact d
    · rw [nick]
      exact Loss.sample (y:=L.finish.west (carry L.k L.tape)) z (far L.k) l
    rw [blank]
    have w := Loss.Blank.observe (r:=reader)
      (y:=L.finish.west (carry L.k L.tape)) z (far L.k) l
    have r : profile 5 .blank t=Fixed.baseline t := by
      rw [profile,show arriving 5 .blank=6 by decide,if_neg (by simp),tone,if_neg (by simp)]
    rw [r]
    exact w
  have r : profile i a t=tone i t := by simp [profile,arriving,u]
  rw [L.unchanged g a u,←run_add,r]
  split
  · exact d
  rw [show 2066+(t-2066)=t by omega]
  exact d

theorem column (g : L.Prepared x i) (e : Faults) (n : Nat)
    (l : t≤2161+9*distance L.k) :
    L.trial x e (L.visit*n+t) sensor=profile (L.state e i n) (e n) t := by
  rw [←L.path (L.boundary g e n) (e n) l]
  split
  · rw [L.before _ _ _ (by omega)]
  rw [←L.after x e n (by unfold distance at l;unfold Loss.remaining;omega),
    show 2066+(t-2066)=t by omega]

theorem silent (g : L.Prepared x i) (e : Faults) (n j : Nat)
    (a : 22≤j) (b : j≤422) : L.trial x e (L.visit*n+j) sensor=false := by
  rw [L.column g e n (by omega)]
  have u : ∀r : Fin 423,22≤r.val → Fixed.startup.testBit r.val=false := by decide +kernel
  have k : Fixed.baseline j=false := by
    rw [Fixed.baseline,if_pos (by omega)]
    exact u ⟨j,by omega⟩ a
  rw [profile]
  split
  · rw [Loss.missed,if_neg (by omega),k]
  rw [Fixed.tone,if_neg (by omega),k]

theorem within (g : L.Prepared x i) (e : Faults) (dense hit : Bool)
    (n t : Nat) (l : t<L.visit) :
    Loss.Detect.test 9 dense hit (L.trial x e) (L.visit*n+t) ↔
      arriving (L.state e i n) (e n)=5 ∧ decide (e n=.nick)=hit ∧
        t=(if hit then 2104 else 2109) := by
  have q := L.ok
  apply Loss.Detect.exactly (d:=2161+9*distance L.k)
    (by unfold Beacon.Long.length distance;omega) (by unfold visit period distance;omega)
    (by unfold visit period distance;omega) _ _ l
  · exact fun _ r => L.column g e n r
  intro j a b
  rw [←Nat.mul_succ]
  exact L.silent g e (n+1) j a b

theorem classified (g : L.Prepared x i) (e : Faults) (dense hit : Bool) (t : Nat) :
    Loss.Detect.test 9 dense hit (L.trial x e) t ↔
      ∃n,t=L.visit*n+(if hit then 2104 else 2109) ∧
        arriving (L.state e i n) (e n)=5 ∧ decide (e n=.nick)=hit := by
  constructor
  · intro p
    have b := Nat.div_add_mod t L.visit
    have a := (L.within g e dense hit (t/L.visit) (t%L.visit)
      (Nat.mod_lt _ (by have := L.long;omega))).mp (by rwa [b])
    rw [a.2.2] at b
    exact ⟨_,b.symm,a.1,a.2.1⟩
  rintro ⟨n,rfl,a,b⟩
  exact (L.within g e dense hit n _ (by unfold visit period;split <;> omega)).mpr
    ⟨a,b,rfl⟩

theorem detected (g : L.Prepared x i) (e : Faults) (dense : Bool) (t : Nat) :
    Loss.Detect.report 9 dense (L.trial x e) t ↔
      ∃n,t=L.visit*n+2104 ∧ L.state e i n=5 ∧ e n≠.blank := by
  have z := Loss.Detect.report_iff (fun n => L.visit*n)
    (fun n => arriving (L.state e i n) (e n)=5) (fun n => decide (e n=.nick))
    (L.classified g e dense) t
  have r (n : Nat) : arriving (L.state e i n) (e n)=5 ↔ L.state e i n=5 ∧ e n≠.blank := by
    rw [arriving]
    split <;> simp_all
  simpa only [r] using z

end Loop
end Rule30.TagRelay.Apex.Feedback
