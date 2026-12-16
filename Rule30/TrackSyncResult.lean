import Rule30.TrackSyncClock

/-! Arbitrary selectively sampled words. Each height has one
calendar and trigger location shared by the entire input family. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Solo.Gate (port)
open Queue.Flare.Focus.Path (elapsed)

theorem accepted {h : Nat} {w : Word} {b : Bool} (s : w.length=size h)
    (x : w[0]?=some false) (y : w[2^h*2]?=some b) (z : w[2^h*4]?=some false) :
    Good h w b := by
  refine ⟨s,?_⟩
  apply List.ext_getElem?
  intro i
  rw [pick_at_of_pos (Nat.two_pow_pos (h+1)),Nat.add_zero,Nat.pow_succ]
  cases i with
  | zero => rw [Nat.mul_zero,x];rfl
  | succ i =>
    cases i with
    | zero => rw [Nat.mul_one,y];rfl
    | succ i =>
      cases i with
      | zero => rw [show 2^h*2*2=2^h*4 by omega,z];rfl
      | succ i =>
        have t : w.length≤2^h*2*(i+1+1+1) := by
          have f := Nat.mul_le_mul_left (2^h*2) (show 3≤i+1+1+1 by omega)
          rw [s,size];omega
        rw [List.getElem?_eq_none t,List.getElem?_eq_none (by simp [trimmed])]

def exampleWord (h : Nat) (b : Bool) : Word :=
  List.ofFn fun i : Fin (size h) => if i.val=2^h*2 then b else false

theorem existsAt (h : Nat) (b : Bool) : Good h (exampleWord h b) b := by
  have p := Nat.two_pow_pos h
  apply accepted
  · exact List.length_ofFn
  all_goals
    rw [exampleWord,List.getElem?_ofFn,dif_pos (by unfold size;omega)]
    simp only [Fin.val_mk]
  · rw [if_neg (by omega)]
  · rw [if_pos True.intro]
  · rw [if_neg (by omega)]

theorem commonTime (h n : Nat) :
    let T := due h
    let J := port (due h) n
    ∀w b,Good h w b →
      let c := computer h w n
      let k := index h
      let E := elapsed table (Weave.input w)
      c.P*(E k+2^(3*k))=T ∧ c.tap (3*k+1)+↑T=J ∧
      c.P*E k<T ∧ T<c.P*E (k+1) ∧ run c.x T J=b ∧
      (queue payload w k).head?=some (!b) ∧
      (Welcome.seen c.x ↔ Weave.Stops (machine payload).compile (false,w)) ∧
      (b=false → Welcome.Arrival c.x (Welcome.arrival T n)) ∧ (b=true → Welcome.quiet c.x) := by
  intro T J w b g
  exact ⟨g.appointment n,placed n,(g.inside n).1,(g.inside n).2,g.cell n,
    g.reached,(g.alarm n).1,(g.alarm n).2.2⟩

theorem unbounded (m : Nat) : ∃h,m<index h ∧ ∀b,∃w,Good h w b := by
  refine ⟨m,?_,fun b => ⟨_,existsAt _ b⟩⟩
  have p := Nat.lt_two_pow_self (n:=m)
  have g := (count m).2
  unfold size at g
  omega

end Rule30.TrackSync
