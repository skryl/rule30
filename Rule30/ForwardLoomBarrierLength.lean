import Rule30.ForwardLoomBarrierRestore

/-! A marked tape has at least four cells. Its entire prefix
except for two final cells fits into a complete check whose
moving band is exterior to the boundary. -/
namespace Rule30.SparseTag.Posting
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (precision)
open Focus.Path (state)
open Offset (raw)

theorem granularity (w : Bits) (i : Nat) (e : w.length%7=0)
    (a : Focus.Path.live program w i) :
    (i+(state program w i).tape.length)%7=0 := by
  induction i with
  | zero => simpa [state,iterateSource,CTS.initial] using e
  | succ i ih =>
    have u := ih (fun j l => a j (by omega))
    have h := a i (by omega)
    rw [Focus.Path.successor,CTS.next]
    have k : ∀ q : Phase,(program.rules q).length%7=0 := by decide +kernel
    cases f : (state program w i).tape with
    | nil => exact False.elim (h f)
    | cons b v =>
      rw [f,List.length_cons] at u
      have t := k (state program w i).phase
      cases b <;> simp <;> omega

def short (w : Bits) := w.take (w.length-2)

variable (d m n : Nat) (b : Bool) {i : Nat}

theorem lengthAtMark (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) :
    let w := raw (d+1) m n b
    let v := (state program w i).tape
    (3*i)/3%program.size=3 ∧ 4≤v.length ∧
      (∃ u,short v=true::u) ∧ precision (3*i) (short v)≤lastAddress i v := by
  intro w v
  have z : (3*i)/3%program.size=3 := by
    have t := congrArg Fin.val ((Focus.Path.reaches a.live).1.symm.trans h.1)
    exact t
  have g : (i+v.length)%7=0 :=
    granularity w i (by unfold w;rw [Offset.length,Offset.size];omega) a.live
  have x : 4≤v.length := by change (3*i)/3%14=3 at z;omega
  refine ⟨z,x,?_,?_⟩
  · have e : v.head?=some true := h.2
    cases f : v with
    | nil => rw [f] at e;cases e
    | cons b u =>
      rw [f] at e x
      rw [List.length_cons] at x
      rw [short,List.length_cons,show u.length+1-2=u.length-2+1 by omega,List.take_succ_cons,
        show b=true from Option.some.inj e]
      exact ⟨_,rfl⟩
  rw [precision,short,List.length_take,lastAddress]
  omega

end Rule30.SparseTag.Posting
