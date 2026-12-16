import Rule30.QuickLibrarySteerStandbyTapFrame

namespace Rule30.Quick.Seven.Library.Steer.Standby.Tap
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! The detector is phase free. It samples one site at three
ticks separated by two ticks. The first hit has a closed form. -/

def good (x : Row) (n : Nat) := ∀k<n,run x (18*k) 2=true
def triple (x : Row) (t : Nat) :=
  run x t 0=true ∧ run x (t+2) 0=true ∧ run x (t+4) 0=true
def beat (t : Nat) := (film .latched).testBit (t%18)

variable {x : Row} {n : Nat}

theorem Head.revisit (h : Head x) (g : good x n) : Head (run x (18*n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    exact (ih (fun k l => g k (by omega))).next (g n (by omega))

theorem Head.beats (h : Head x) (g : good x n) (t : Nat) (l : t<18*n+2) :
    run x t 0=beat t := by
  have z := h.revisit g
  by_cases u : t<18*n
  · have a := h.revisit (n:=t/18) (fun k v => g k (by omega))
    have b := a.site (g _ (by omega)) (t%18) (by omega)
    rw [←run_add,Nat.div_add_mod] at b
    exact b
  rcases (show t=18*n ∨ t=18*n+1 by omega) with rfl|rfl
  · rw [beat,show 18*n%18=0 by omega];exact z.zero
  rw [beat,show (18*n+1)%18=1 by omega,run_add]
  change localRule (run x (18*n) (-1)) (run x (18*n) 0) (run x (18*n) 1)=false
  have a : run x (18*n) (-1)=true := z.west 0
  rw [a,z.zero,z.one];rfl

theorem clean : ∀t : Fin 18,¬(beat t.val=true ∧ beat (t.val+2)=true ∧
    beat (t.val+4)=true) := by decide +kernel

theorem Head.before (h : Head x) (g : good x n) (t : Nat) (l : t<18*n-2) :
    ¬triple x t := by
  rw [triple,h.beats g _ (by omega),h.beats g _ (by omega),h.beats g _ (by omega)]
  have a := clean ⟨t%18,by omega⟩
  simp only [beat,show (t%18+2)%18=(t+2)%18 by omega,
    show (t%18+4)%18=(t+4)%18 by omega, Nat.mod_mod] at a
  exact a

theorem Head.first (h : Head x) (g : good x n) (q : run x (18*n) 2=false) :
    triple x (18*n-2) ∧ ∀t<18*n-2,¬triple x t := by
  refine ⟨?_,h.before g⟩
  have a := h.revisit g
  have p := a.low q
  rw [←run_add,←run_add] at p
  by_cases l : n=0
  · subst n
    exact ⟨h.zero,p⟩
  rw [triple,show 18*n-2+2=18*n by omega,show 18*n-2+4=18*n+2 by omega]
  refine ⟨?_,a.zero,p.1⟩
  rw [h.beats g _ (by omega),beat,show (18*n-2)%18=16 by omega];rfl

private theorem pos {b : Bool} (f : b=false → False) : b=true := by
  cases b
  · exact False.elim (f rfl)
  rfl

theorem Head.alarm (h : Head x) :
    (∃t,triple x t) ↔ ∃n,run x (18*n) 2=false := by
  constructor
  · rintro ⟨t,b⟩
    apply Classical.byContradiction
    intro f
    have g : good x (t+1) := fun k _ => pos (fun e => f ⟨k,e⟩)
    exact h.before g t (by omega) b
  rintro ⟨n,q⟩
  apply Classical.byContradiction
  intro f
  have g (m : Nat) : good x m := by
    induction m with
    | zero => exact fun k l => by omega
    | succ m ih =>
      intro k l
      by_cases a : k=m
      · subst k
        exact pos (fun e => f ⟨_,(h.first ih e).1⟩)
      exact ih k (by omega)
  exact f ⟨_,(h.first (g n) q).1⟩

end Rule30.Quick.Seven.Library.Steer.Standby.Tap
