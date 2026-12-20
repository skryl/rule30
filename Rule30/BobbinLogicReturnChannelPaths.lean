import Rule30.BobbinLogicReturnChannelOrbit
import Rule30.BobbinLogicBranchCompile

/-! Five independently prescribed paths. Each first cursor selects
one path. There is no need to prescribe a whole action below it,
so the free weight of each branch can meet all five compatibility
equations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel.Paths
open Action (act)
open Branch (weight jump)
open Drift (Sends control ones flat)
set_option Elab.async false

def fix (s t : Tape) (m : Digit) := m-weight (control true t)-weight (control false s)
def bridge (s t : Tape) (m : Digit) :=
  control false s++ones (fix s t m).val++control true t

theorem mass (s t : Tape) (m : Digit) : weight (bridge s t m)=m := by
  rw [bridge,Branch.joinWeight,Branch.joinWeight,
    show ∀a : Digit,weight (ones a.val)=a by decide,fix]
  exact (show ∀i j m : Digit,i+(m-j-i)+j=m by decide) _ _ _

theorem drives {s t : Tape} (e : s.length=t.length) (m : Digit) :
    act (bridge s t m) s=t := by
  have a : Sends s (control false s) (flat s.length) [] := Drift.erased false s
  have b : Sends (flat t.length) (control true t) t [] := Drift.erased true t
  rw [←e] at b
  exact ((a.join (Drift.hold _ (fix s t m).val)).join b).1

def start : Tape → Tape → Digit
  | i::_,j::_ => j-i
  | _,_ => 0

theorem offset {s t : Tape} (e : s.length=t.length) (m : Digit) :
    jump (bridge s t m)=start s t := by
  cases s with
  | nil =>
    have h : t=[] := List.eq_nil_of_length_eq_zero e.symm
    have k (d : Bool) : control d []=[] := by
      change Drift.plan d 0 []=[]
      rw [Drift.plan]
    rw [h,bridge,fix,k,k]
    decide +revert +kernel
  | cons i s =>
    cases t with
    | nil => contradiction
    | cons j t =>
      have h := drives e m
      rw [act,Affine.endAt] at h
      exact (show ∀a b c : Digit,a+b=c → b=c-a by decide) _ _ _ (List.cons.inj h).1

/-- Prescribe a single path for each of the five possible leading
cursors. The very first translation must be common to all five. -/
theorem all (n : Nat) (d : Digit) (u v : Digit → Tape)
    (a : ∀i,(u i).length=n) (b : ∀i,(v i).length=n) :
    ∃w,∀i,act w (i::u i)=(i+d)::v i := by
  let s i := start (u i) (v i)
  let m i := Branch.sum s+s (i-1)-s i
  let g i := bridge (u i) (v i) (m i)
  have l (i : Digit) := (a i).trans (b i).symm
  have h : Branch.shifts g=s := funext fun i => offset (l i) (m i)
  have c : Branch.Compatible g := by
    intro i
    rw [h]
    exact mass _ _ _
  obtain ⟨w,p⟩ := Branch.compile n d g c
  refine ⟨w,fun i => ?_⟩
  rw [p _ _ (a i)]
  exact congrArg (List.cons _) (drives (l i) (m i))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel.Paths
