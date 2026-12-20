import Rule30.HiddenFollowPhase

/-!
Each cold section advances its own phase by one at every tick.
Its western edge supplies the same clock 13 phases ahead,
whichever instruction was installed. Further sections can keep
waiting until a pulse arrives from the east.
-/
namespace Rule30.HiddenFollow.Phase
open HiddenTile
open Ruler (frame)

set_option maxRecDepth 4096
set_option exponentiation.threshold 1400

set_option maxHeartbeats 8000000 in
theorem cycle : ∀ b, ∀ p : Fin 34,
    body b p.val<2^(span b) ∧ eff (body b p.val)=pair (p.val+13) ∧
    ∀ q : Fin 4, eff q.val=pair p.val →
      tick (2^(span b)*q.val+body b p.val)%2^(span b)=body b (p.val+1) := by
  decide +kernel

theorem parts (b : Bool) (p : Nat) :
    body b p<2^(span b) ∧ eff (body b p)=pair (p+13) ∧
    ∀ q : Fin 4, eff q.val=pair p →
      tick (2^(span b)*q.val+body b p)%2^(span b)=body b (p+1) := by
  have e := cycle b ⟨p%34,by omega⟩
  dsimp only [body,pair] at e ⊢
  rw [Nat.mod_mod,show (p%34+13)%34=(p+13)%34 by omega,
    show (p%34+1)%34=(p+1)%34 by omega] at e
  exact e

def Cold (x : Row) (j : Int) (p : Nat) : List Bool → Prop
  | [] => True
  | b::bs => Strip x (j-↑(span b)) (span b) (body b p) ∧
      Cold x (j-↑(span b)) (p+13) bs

variable {x : Row} {j : Int} {p q t : Nat} {b : Bool} {bs : List Bool}

theorem exposed (h : Strip x j (span b) (body b p)) : Border x j (p+13) := by
  have z : 2≤span b := by cases b <;> decide
  exact ⟨body b p,fun i l => h i (by omega),(parts b p).2.1⟩

theorem Border.small (h : Border x j p) :
    ∃ q : Fin 4, Strip x j 2 q.val ∧ eff q.val=pair p := by
  obtain ⟨u,z,e⟩ := h
  refine ⟨⟨u%4,by omega⟩,z.trim (Nat.le_refl _) rfl,?_⟩
  dsimp only
  rw [←e,eff,eff,Nat.mod_mod,show u%4%2=u%2 by omega]

theorem Cold.advance (h : Cold (frame x t) j p bs) (e : Border (frame x t) j p) :
    Cold (frame x (t+1)) j (p+1) bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    obtain ⟨q,u,v⟩ := e.small
    have k := Pace.join h.1 u (parts b p).1
    exact ⟨k.next.trim (by omega) ((parts b p).2.2 q v),
      by rw [show p+1+13=p+13+1 by omega];exact ih h.2 (exposed h.1)⟩

theorem Cold.rephase (h : Cold x j p bs) (e : p%34=q%34) : Cold x j q bs := by
  induction bs generalizing j p q with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    rw [body,←e]
    exact ⟨h.1,ih h.2 (by omega)⟩

theorem Cold.wait (h : Cold x j p bs) (e : ∀ i<t, Border (frame x i) j (p+i)) :
    Cold (frame x t) j (p+t) bs := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih => exact (ih (fun i l => e i (by omega))).advance (e t (by omega))

end Rule30.HiddenFollow.Phase
