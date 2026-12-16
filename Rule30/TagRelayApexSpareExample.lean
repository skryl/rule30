import Rule30.TagRelayApexSpareResult

/-! Separate arbitrary numbers of skipped launches, blanked packets and nicked packets. Compare the two fixed observers on the same trace. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open HiddenTile.Holly.Home.Four (Store)
open Fir (view)
open Guardian (Mode)
open Bridge (compile output script)
namespace Repeater.Spare
open Clear (live)
open Rule30.TagRelay.Sixteen.Switch (Table)
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000
variable {x y : Row} {n k : Nat} {i : Nibble} {f : Feed} {m : Mask} {r : Active}

variable {t : Nat}

open Guardian (Faults)
open Rule30.Packet (Has)

open Beacon.Long (count)
open Clear (allOpen burst)

theorem primary (g : Start x f m r) (a : Faults) (b : Mask) (dense hit : Bool) (t : Nat) :
    Loss.Detect.test count dense hit (trial x a b) t ↔
      ∃n,t=length*n+(if hit then 2104 else 2109) ∧
        ((queue f r n=[] ∧ live m b n=true) ∧ a n≠.blank) ∧ decide (a n=.nick)=hit := by
  have w (n t : Nat) (l : t<length) :
      Loss.Detect.test count dense hit (trial x a b) (length*n+t) ↔
        ((queue f r n=[] ∧ live m b n=true) ∧ a n≠.blank) ∧
          decide (a n=.nick)=hit ∧ t=(if hit then 2104 else 2109) := by
    have p (v : Nibble) (e : Mode) : Sustain.arriving v e=5 ↔ v=5 ∧ e≠.blank := by
      cases e <;> decide +revert +kernel
    rw [←armed,←p]
    exact Loss.Detect.exactly (d:=394912) (by decide) (by decide) (by decide)
      (column g a b n) (fun j u h => quiet g a b n j u (by omega)) l
  constructor
  · intro h
    have d := Nat.div_add_mod t length
    obtain ⟨q,r,p⟩ := (w (t/length) (t%length) (Nat.mod_lt t (by decide))).mp (by rwa [d])
    rw [p] at d
    exact ⟨_,d.symm,q,r⟩
  rintro ⟨n,rfl,q,p⟩
  exact (w n _ (by split <;> decide)).mpr ⟨q,p,rfl⟩

theorem surviving (g : Start x f m r) (a : Faults) (b : Mask) (dense : Bool) (t : Nat) :
    Loss.Detect.report count dense (trial x a b) t ↔
      ∃n,t=length*n+2104 ∧ (queue f r n=[] ∧ live m b n=true) ∧ a n≠.blank :=
  Loss.Detect.report_iff (fun n => length*n)
    (fun n => (queue f r n=[] ∧ live m b n=true) ∧ a n≠.blank)
    (fun n => decide (a n=.nick)) (primary g a b dense) t

/-- Completely erase q actual packets after skipping p launches,
then damage r packets and let the others through. -/
def faults (p q r : Nat) : Faults := fun k =>
  if k<13+p+q then .blank else if k<13+p+q+r then .nick else .pass

theorem eligible (p n : Nat) :
    queue (play allOpen) 0 n=[] ∧ live (permit allOpen) (burst p) n=true ↔ 13+p≤n := by
  have h : queue (play allOpen) 0 n=[] ↔ 13≤n := halts _
  rw [h]
  cases n with
  | zero => simp
  | succ n =>
    have h : permit allOpen (n+1)=true := rfl
    simp only [live,h,burst,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
    omega

theorem retry (g : Start x (play allOpen) (permit allOpen) 0)
    (p q r : Nat) (dense : Bool) (t : Nat) :
    let v := trial x (faults p q r) (burst p)
    (Rescue.signal count v t ↔ ∃n,t=length*n ∧ 13+p≤n) ∧
    (Loss.Detect.report count dense v t ↔ ∃n,t=length*n+2104 ∧ 13+p+q≤n) ∧
    (Loss.Detect.test count dense false v t ↔ ∃n,t=length*n+2109 ∧ 13+p+q+r≤n) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [reported g,eligible]
  · rw [surviving g]
    apply exists_congr
    intro n
    rw [eligible,faults]
    by_cases u : n<13+p+q <;> by_cases v : n<13+p+q+r <;> simp [u,v] <;> omega
  rw [primary g]
  apply exists_congr
  intro n
  rw [eligible,faults]
  by_cases u : n<13+p+q <;> by_cases v : n<13+p+q+r <;> simp [u,v] <;> omega

theorem silent (g : Start x (play allOpen) (permit allOpen) r)
    (h : 1≤r.val ∧ r.val≤11) (a : Faults) (b : Mask) (t : Nat) :
    ¬Rescue.signal count (trial x a b) t := by
  rw [reported g]
  rintro ⟨n,_,w,_⟩
  exact healthy r h n w

end Repeater.Spare


end Rule30.TagRelay.Apex
