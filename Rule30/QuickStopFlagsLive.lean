import Rule30.QuickStopFlagsRow
import Rule30.CompassQueueFlareGroveWritten

/-! At every test the physical bit comes from a generated symbol
of the source computation. All flags have passed the head again
by the time the growing stem is the whole tape. -/
namespace Rule30.Quick.Stop.Flags
open Rotor.Front.Pair.Compass.Queue.Flare
open Grove (target program flag input base stepAt side rack stem fuel written output)
open Focus.Path (plus)

variable {d : Nat} {w : Tape}

private theorem remaining (s : Grove.Entry) (j : Nat) :
    s.tape.length≤(iterateSource CTS.next s j).tape.length+j := by
  induction j generalizing s with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have a : s.tape.length≤(CTS.next s).tape.length+1 := by
      rw [CTS.next]
      cases y : s.tape with
      | nil => simp [y]
      | cons b v => cases b <;> simp
    rw [iterateSource]
    have := ih (CTS.next s)
    omega

theorem consumed (w v : Tape) :
    iterateSource CTS.next (side (rack w++v)) (6*w.length)=side v := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have e (v : Tape) : iterateSource CTS.next (side (flag b++v)) 6=side v := by
      cases b <;> simp [side,iterateSource,CTS.next,flag,program,Grove.expand,Grove.chunk,Grove.triple]
        <;> exact ⟨rfl,rfl⟩
    rw [rack,List.append_assoc,List.length_cons,show 6*(w.length+1)=6+6*w.length by omega,
      plus,e,ih]

theorem grows (h : w.length=2^d) (k : Nat) :
    source d w (6*base d+3+6*w.length+6*k)=side (stem (fuel d+k)) := by
  have v := Grove.continueGrowing (fuel d-2) k
  rw [show fuel d-2+2=fuel d by unfold fuel;omega,
    show fuel d-2+k+2=fuel d+k by unfold fuel;omega] at v
  change iterateSource CTS.next (Grove.home _) _=_
  rw [plus,plus _ (6*base d+3), (Grove.shift d h).1,consumed]
  exact v.1

theorem productive (h : w.length=2^d) (j : Nat) : ¬CTS.halted (source d w j) := by
  have a := Grove.shift d h
  by_cases l : j<6*base d+3
  · exact (a.2 j l).1
  change ¬CTS.halted (iterateSource CTS.next (Grove.home _) j)
  rw [show j=6*base d+3+(j-(6*base d+3)) by omega,plus,a.1]
  by_cases v : j-(6*base d+3)<6*w.length
  · intro y
    have z := remaining (side (rack w++stem (fuel d))) (j-(6*base d+3))
    rw [show (iterateSource CTS.next _ _).tape=[] from y,List.length_nil] at z
    change (rack w++stem (fuel d)).length≤_ at z
    rw [List.length_append,Grove.rackLength] at z
    omega
  let q := j-(6*base d+3)-6*w.length
  rw [show j-(6*base d+3)=6*w.length+q by unfold q;omega,plus,consumed]
  have z := Grove.continueGrowing (fuel d-2) (q+1)
  rw [show fuel d-2+2=fuel d by unfold fuel;omega] at z
  exact (z.2 q (by omega)).1

theorem phase (h : w.length=2^d) (j : Nat) : (source d w j).phase.val=j%6 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have q := productive h j
    rw [show source d w (j+1)=CTS.next (source d w j) from Focus.Path.successor ..,CTS.next]
    cases v : (source d w j).tape with
    | nil => exact False.elim (q v)
    | cons b y =>
      change ((source d w j).phase.val+1)%6=_
      omega

theorem accounting (h : w.length=2^d) (j : Nat) :
    (source d w j).tape=(input d w++written (input d w) j).drop j := by
  induction j with
  | zero => simp [source,Grove.atStep,Focus.Path.state,CTS.initial,iterateSource,written]
  | succ j ih =>
    have q := productive h j
    have l : j<(input d w++written (input d w) j).length := by
      apply Nat.gt_of_not_le
      exact fun r => q (ih.trans (List.drop_eq_nil_of_le r))
    rw [written,←List.append_assoc,List.drop_append_of_le_length (by omega),
      ←List.drop_drop,←ih,show source d w (j+1)=CTS.next (source d w j)
        from Focus.Path.successor ..,CTS.next,output]
    change ((match (source d w j).tape with
      | [] => source d w j
      | b::rest => ⟨_,if b then rest++program.rules (source d w j).phase else rest⟩ :
        Grove.Entry).tape)=_
    unfold source at *
    cases f : (Grove.atStep (input d w) j).tape with
    | nil => exact False.elim (q f)
    | cons b s => cases b <;> simp

theorem reading (h : w.length=2^d) (k : Nat) :
    (source d w (stepAt k)).tape.head?=some (run (start d w) (22*k+14) 0) := by
  have a : (source d w (stepAt k)).phase=target.mark := by
    apply Fin.ext
    rw [phase h,stepAt]
    change (6*k+5)%6=5
    omega
  have e := trial_input h k
  rw [Rule30.Plan.Target.marked,and_iff_right a] at e
  have q := productive h (stepAt k)
  cases v : (source d w (stepAt k)).tape with
  | nil => exact False.elim (q v)
  | cons b y =>
    rw [v] at e
    cases b <;> cases z : run (start d w) (22*k+14) 0 <;> simp [z] at e ⊢

theorem generated (h : w.length=2^d) (i : Nat) :
    let j := stepAt (base d+i)
    (input d w).length≤j ∧
    (written (input d w) j)[j-(input d w).length]?=some (run (start d w) (22*(base d+i)+14) 0) := by
  have l := Grove.fresh d i h
  have a := reading h (base d+i)
  rw [accounting h,List.head?_drop,List.getElem?_append_right l] at a
  exact ⟨l,a⟩

end Rule30.Quick.Stop.Flags
