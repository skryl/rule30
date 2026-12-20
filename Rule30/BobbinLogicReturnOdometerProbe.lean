import Rule30.BobbinLogicReturnOdometerCode
import Rule30.BobbinLogicBranchFeedback

/-! Place a fixed probe at a variable cut of the odometer bank.
The probe preserves every earlier cursor and offers an arbitrary
phase increment at the end of the read. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer
open Action (act below rep)
open Branch (jump)
set_option Elab.async false

def Reader (k : Nat) (f : Nat → Digit) (u : Tape) :=
  ∀i,i<5^k → act u (encode k i)=encode k i ∧ jump (below u (encode k i))=f i

/-- The data in this probe consist solely of its position. -/
theorem reader (k : Nat) (f : Nat → Digit) : ∃u,Reader k f u := by
  classical
  let values (s : Tape) :=
    if h : ∃i,i<5^k ∧ encode k i=s then f h.choose else 0
  have v (i : Nat) (b : i<5^k) : values (encode k i)=f i := by
    have z : ∃j,j<5^k ∧ encode k j=encode k i := ⟨i,b,rfl⟩
    simp only [values,dif_pos z]
    exact congrArg _ (inject z.choose_spec.1 b z.choose_spec.2)
  cases k with
  | zero =>
    refine ⟨rep [3] (f 0).val,fun i b => ?_⟩
    rw [Nat.pow_zero] at b
    rw [show i=0 by omega,encode]
    exact ⟨rfl,(show ∀q : Digit, jump (rep [3] q.val)=q by decide) _⟩
  | succ k =>
    let n := 29*(k+1)
    obtain ⟨w,j,m,h⟩ := Branch.table n 0 0
      (fun p d => if p.length+1=n then values (p++[d]) else 0)
    have same : Branch.Same n w [] := by
      have g := Branch.determine (n-1) (w:=w) (v:=[]) ⟨j,m⟩
      rw [Nat.sub_add_cancel (by unfold n;omega)] at g
      apply g
      intro s l d a
      have e := h s (by omega) d a
      dsimp only at e
      rw [if_neg (by omega)] at e
      rw [e,Branch.labels,(Drift.Sends.empty _).2]
      rfl
    refine ⟨w,fun i b => ⟨(same _ (length _ _)).trans (Action.none _),?_⟩⟩
    obtain ⟨s,e⟩ := final k i
    have l := length (k+1) i
    rw [e,List.length_append,List.length_singleton] at l
    have y := h s (by unfold n;omega) 0 (by decide)
    dsimp only at y
    change s.length+1=n at l
    rw [if_pos l,←e,v i b] at y
    exact y

def bank (k : Nat) (u : Tape) (i : Nat) := rep unit i++u++rep unit (5^k-i)

theorem inspect {k i : Nat} {u : Tape} {f : Nat → Digit} (a : Reader k f u) (b : i<5^k) :
    Drift.Sends (encode k 0) (bank k u i) (encode k 0) (below u (encode k i)++unit) := by
  have l := divide k i
  rw [Nat.div_eq_of_lt b,rep] at l
  have r := add k i (5^k-i) b
  rw [Nat.add_sub_of_le (Nat.le_of_lt b),
      (exact k (5^k) 0).mpr (by rw [Nat.mod_self,Nat.zero_mod]),
      Nat.div_self (Nat.pow_pos (by decide)),rep,rep,List.append_nil] at r
  exact (l.join ⟨(a i b).1,rfl⟩).join r

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer
