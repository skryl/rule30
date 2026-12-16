import Rule30.TrackLyricWestShadowRead

/-! Dropping the initial launch condition admits every other input's
complete physical report. It also admits a report with any prescribed
command count, arbitrarily late on every nonempty input row. -/
namespace Rule30.TrackLyric.West.Shadow
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Slots (trace)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1450

variable {p : CTS.Program} {f : Nat → Bool} {n k m t r q : Nat} {u v w : Word}

theorem replay (h : p.size ∣ n) (l : w.length<n) (z : w≠[]) (v : Word) (m : Nat) :
    chain p (trace p w) (offset w n v) m ↔ ∃t,report p ((Queue.code p).row v) m t := by
  rw [measured p l z]
  have u : Queue.State (CTS.initial p v) (Queue.install p (3*n) v) :=
    ⟨3*n,by rw [←Nat.add_zero n,phase h 0];exact Fin.ext (by simp [CTS.initial,Queue.phase]),rfl⟩
  constructor
  · rintro ⟨t,g⟩
    obtain ⟨i,j,b⟩ := (Queue.observer p v).mp ((Queue.correct u).mpr ⟨_,_,g⟩)
    obtain ⟨rfl,_⟩ := Queue.unique u ((scaled h v i j).mp b) g
    exact ⟨j,b⟩
  rintro ⟨t,b⟩
  exact ⟨_,(scaled h v m t).mp b⟩

theorem completeRun (p : CTS.Program) (z : w≠[]) (cut : Nat) :
    ∃n,p.size ∣ n ∧ w.length<n ∧ ∀v,cut<offset w n v ∧
      (∀m,chain p (trace p w) (offset w n v) m ↔ ∃t,report p ((Queue.code p).row v) m t) ∧
      ((∃m,chain p (trace p w) (offset w n v) m) ↔
        Halts CTS.next CTS.halted (CTS.initial p v)) := by
  obtain ⟨n,h,l,d⟩ := big p w cut
  refine ⟨n,h,l,fun v => ⟨d v,replay h l z v,?_⟩⟩
  simp only [replay h l z v]
  exact (Queue.observer p v).symm

theorem positiveEnd (h : chain p f q m) :
    ∃s i,q≤s ∧ i<Slots.span p s ∧ (∀j,j<i → Slots.pair p f s j true=(false,false)) ∧
      q<Slots.date p s i 5 ∧ f (Slots.date p s i 5)=true ∧ f (Slots.date p s i 4)=false := by
  induction h with
  | @terminal q d =>
    obtain ⟨i,l,b,c⟩ := d
    have e : Slots.bBit p f q i true=false := congrArg Prod.snd b
    have x : Slots.aBit p f q i true=true := congrArg Prod.fst b
    rw [Slots.aBit,e] at x
    refine ⟨q,i,Nat.le_refl _,l,c,?_,x,e⟩
    rw [Slots.date]
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (positive p))
    have := Nat.two_pow_pos (Slots.exponent p q i 5)
    unfold Slots.lag
    omega
  | next _ e _ ih =>
    obtain ⟨s,i,a,b,c,d,r,y⟩ := ih
    exact ⟨s,i,by omega,b,c,by omega,r,y⟩

theorem zeros (p : CTS.Program) (l : w.length<n) (z : w≠[]) (m : Nat) :
    chain p (trace p w) (offset w n (List.replicate m false)) m := by
  induction m generalizing n with
  | zero => exact .terminal (codeAt p (Nat.le_of_lt l) [])
  | succ m ih =>
    let v := List.replicate m false
    rw [List.replicate_succ]
    refine .next (codeAt p (Nat.le_of_lt l) (false::v)) (next p l z false v).1 ?_
    rw [(next p l z false v).2,show Queue.production p (3*n) false=[] by rfl,List.append_nil]
    exact ih (by omega)

theorem anyCount (p : CTS.Program) (z : w≠[]) (cut m : Nat) :
    ∃q,cut<q ∧ chain p (trace p w) q m ∧ ∃t,q<t ∧ trace p w t=true := by
  obtain ⟨n,_,l,d⟩ := big p w cut
  have a := zeros p l z m
  obtain ⟨_,_,_,_,_,e,b,_⟩ := positiveEnd a
  exact ⟨_,d _,a,_,e,b⟩

end Rule30.TrackLyric.West.Shadow
