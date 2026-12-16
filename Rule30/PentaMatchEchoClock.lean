import Rule30.PentaMatchEcho

/-! Exact clock threshold for this example. A clock divisible by
128 can just re-read an input bit on ray −15. That easy detector is
not a generated command, and concerns only this two-tape family. -/
namespace Rule30.Penta.Match.Echo
open Veil.Echo (view sees Fits)
open Ruler (frame)
set_option Elab.async false
variable {clock : Nat}

theorem cover {m : Nat} (n : Nat) (h : ¬2^(n+1) ∣ m) :
    ∃c, c%2=1 ∧ m ∣ 2^n*c := by
  induction n generalizing m with
  | zero =>
    exact ⟨m,by rw [show 2^(0+1)=2 by decide] at h;omega,Nat.dvd_mul_left ..⟩
  | succ n ih =>
    by_cases e : 2 ∣ m
    · obtain ⟨u,rfl⟩ := e
      have g : ¬2^(n+1) ∣ u := fun d => h (by
        rw [Nat.pow_succ']
        exact Nat.mul_dvd_mul_left 2 d)
      obtain ⟨c,a,b⟩ := ih g
      refine ⟨c,a,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left 2 b
    exact ⟨m,by omega,Nat.dvd_mul_left ..⟩

theorem fits (h : ¬128 ∣ clock) : Fits q clock := by
  obtain ⟨c,a,b⟩ := cover 6 (m:=clock) h
  exact ⟨c,a,by rw [stepSize];exact b⟩

def one : Veil.Echo.Detector := fun phase z => phase=0 ∧ z 0 0=true

theorem byPhase (boot b : Bool) (r : Nat) :
    view (source boot b) (-15) (128*r) 0 0=(!b) := by
  have y : q.tap 1= -15 := by simpa [Veil.rank,dist] using taps ⟨0,by decide⟩
  have a : 128*r=q.P*(4*r) := by rw [stepSize];omega
  rw [view,row,Nat.add_zero,Int.natCast_zero,Int.add_zero,←y,a,q.offset]
  have h := parity boot b
  rw [show start boot b+4*r=2^1*(start boot b/2+2*r) by omega,q.active]
  have z : start boot b/2%2=(!b).toNat := by cases boot <;> cases b <;> decide
  rw [Nat.add_mul_mod_self_left,z]
  cases b <;> decide

theorem separates (h : 128 ∣ clock) (boot b : Bool) :
    sees (source boot b) (-15) clock 0 one ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [halts]
  constructor
  · rintro ⟨t,_,e,g⟩
    obtain ⟨r,rfl⟩ := Nat.dvd_trans h (Nat.dvd_of_mod_eq_zero e)
    rw [byPhase] at g
    simpa using g
  intro g
  refine ⟨128*0,Nat.zero_le _,by simp,?_⟩
  rw [byPhase,g];rfl

theorem threshold (clock : Nat) (boot : Bool) :
    (∃(i : Int) (cut : Nat) (D : Veil.Echo.Detector),
      ∀b : Bool, sees (source boot b) i clock cut D ↔ Halts CTS.next CTS.halted (initial b)) ↔
      128 ∣ clock := by
  constructor
  · rintro ⟨i,cut,D,e⟩
    exact Classical.byContradiction fun h => blocked (fits h) boot i cut D e
  exact fun h => ⟨-15,0,one,separates h boot⟩

end Rule30.Penta.Match.Echo
