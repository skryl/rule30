import Rule30.QuickLibrarySteerStandbyRun

namespace Rule30.Quick.Seven.Library.Steer.Standby
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Six consecutive lows at the fixed site zero. A receiver
may start at any tick. There is no external phase test. -/

def silent (m : Nat → Bool) (t : Nat) := ∀i : Fin 6,m (t+i.val)=false

theorem clean : ∀k : Fin 18,¬∀i : Fin 6,
    (film .standby).testBit ((k.val+i.val)%18)=false := by decide +kernel

variable {x : Row} {a : Stream}

theorem Board.idle (h : Board x false) (t : Nat) :
    run x t 0=(film .standby).testBit (t%18) := by
  have e : state empty (t/18)=false := Bool.eq_false_iff.mpr (by
    intro e;have g := (once _ _).mp e;simp [empty] at g)
  rw [←plain,h.site,e,show choose false (empty (t/18))=.standby by simp [empty];decide]

theorem Board.waiting (h : Board x false) (t : Nat) : ¬silent (fun u => run x u 0) t := by
  intro g
  apply clean ⟨t%18,by omega⟩
  intro k
  have p : run x (t+k.val) 0=false := g k
  rw [h.idle,show (t+k.val)%18=(t%18+k.val)%18 by omega] at p
  exact p

theorem Board.latched (h : Board x false) {k : Nat} (p : (a k).val≠0)
    (n : Nat) (u : k<n) (i : Nat) (l : i<18) :
    record x a (18*n+i)=(film .latched).testBit i := by
  rw [h.frameSite a n i l,(once a n).mpr ⟨k,u,p⟩]
  rfl

theorem Board.always (h : Board x false) {k : Nat} (p : (a k).val≠0)
    (n : Nat) (u : k<n) : silent (record x a) (18*n+1) := by
  intro i
  rw [Nat.add_assoc,h.latched p n u _ (by omega)]
  exact (show ∀i : Fin 6,(film .latched).testBit (1+i.val)=false by decide) i

theorem Board.alarm (h : Board x false) (a : Stream) (cutoff : Nat) :
    (∃t≥cutoff,silent (record x a) t) ↔ ∃k,(a k).val≠0 := by
  constructor
  · rintro ⟨t,_,b⟩
    apply Classical.byContradiction
    intro miss
    have e : a=empty := by
      funext i
      exact Fin.ext (Classical.byContradiction (fun l => miss ⟨i,l⟩))
    rw [e] at b
    exact h.waiting t (fun i => (plain _ _).symm.trans (b i))
  rintro ⟨k,p⟩
  exact ⟨18*(k+cutoff+1)+1,by omega,h.always p _ (by omega)⟩

theorem retries (h : Board x false) (original observed : Stream)
    (sub : ∀k,(observed k).val≠0 → ∃i,(original i).val≠0)
    (some : (∃k,(original k).val≠0) → ∃i,(observed i).val≠0) (cutoff : Nat) :
    (∃t≥cutoff,silent (record x observed) t) ↔ ∃k,(original k).val≠0 := by
  rw [h.alarm]
  exact ⟨fun ⟨k,p⟩ => sub k p,some⟩

end Rule30.Quick.Seven.Library.Steer.Standby
