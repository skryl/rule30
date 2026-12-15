import Rule30.CompassQueueLampEncoding

/-! Any fixed marked instruction may be sampled after an arbitrary
zero prefix. The capture strobe is independent of the bit or any
higher tape contents. The whole calibrated Queue still runs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
open Pulse (Word)
open CTS (Program Config initial next)
open Plan (Target)
open Quad.Glider.Lamp (seen)

def blank (a : Nat) (w : Word) := List.replicate a false++w

def delay (j : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => skip j false+delay (j+3) a

theorem transport (j a : Nat) (w : Word) :
    launch j (blank a w)+delay j a=launch (j+3*a) w := by
  induction a generalizing j with
  | zero => simp [blank,delay]
  | succ a ih =>
    rw [delay,show blank (a+1) w=false::blank a w from rfl,←Nat.add_assoc,pop,ih]
    rw [show j+3+3*a=j+3*(a+1) by omega]

theorem rotated (p : Program) (j a : Nat) (w : Word) :
    iterateSource next (⟨Queue.phase p j,blank a w⟩ : Config p) a=
      ⟨Queue.phase p (j+3*a),w⟩ := by
  induction a generalizing j with
  | zero => simp [blank,iterateSource]
  | succ a ih =>
    have u : next (⟨Queue.phase p j,blank (a+1) w⟩ : Config p)=
        ⟨Queue.phase p (j+3),blank a w⟩ := by
      rw [show blank (a+1) w=false::blank a w from rfl,next]
      dsimp only
      congr 1
      exact Fin.ext (rotation p j)
    rw [iterateSource,u,ih,show j+3+3*a=j+3*(a+1) by omega]

def slot (a : Nat) := 3*a+1
def date (a : Nat) := delay 0 a+skip (3*a) false

theorem observe (p : Target) (a : Nat) (w : Word) (h : a%p.prog.size=p.mark.val) :
    seen ((code p.prog (slot a) (date a)).row (blank a w)) ↔
      p.marked (iterateSource next (initial p.prog (blank a w)) a) := by
  have e : Queue.phase p.prog (3*a)=p.mark := by
    apply Fin.ext
    simp only [Queue.phase,Nat.mul_div_cancel_left _ (by decide : 0<3)]
    exact h
  have z : initial p.prog (blank a w)=
      (⟨Queue.phase p.prog 0,blank a w⟩ : Config p.prog) := by
    simp [initial,Queue.phase]
  rw [encoded,z,rotated,Nat.zero_add]
  apply command _ _ _ (3*a) 0 _ rfl e
  dsimp only
  rw [date,←Nat.add_assoc,transport,Nat.zero_add,Nat.mul_zero,Nat.add_zero]

theorem silent (p : Target) {c : Config p.prog} (h : true∉c.tape) (m : Nat) :
    ¬p.marked (iterateSource next c m) := by
  induction m generalizing c with
  | zero =>
    rintro ⟨_,a⟩
    apply h
    exact List.mem_of_mem_head? a
  | succ m ih =>
    rw [iterateSource]
    apply ih
    unfold next
    cases e : c.tape with
    | nil => simp [e]
    | cons b w =>
      rw [e] at h
      cases b <;> simp_all

theorem exact (p : Target) (a b : Nat) (v : Bool) (h : a%p.prog.size=p.mark.val) :
    let w := blank a (v::List.replicate b false)
    seen ((code p.prog (slot a) (date a)).row w) ↔
      Halts next p.marked (initial p.prog w) := by
  dsimp only
  rw [observe _ _ _ h]
  constructor
  · exact fun g => ⟨a,g⟩
  rintro ⟨m,g⟩
  cases v
  · exact False.elim (silent p (by simp [initial,blank]) m g)
  have z (w : Word) : initial p.prog w=(⟨Queue.phase p.prog 0,w⟩ : Config p.prog) := by
    simp [initial,Queue.phase]
  rw [z,rotated,Nat.zero_add,Target.marked]
  refine ⟨Fin.ext ?_,rfl⟩
  simp only [Queue.phase,Nat.mul_div_cancel_left _ (by decide : 0<3)]
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
