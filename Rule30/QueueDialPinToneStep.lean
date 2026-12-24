import Rule30.QueueDialPinToneRay
import Rule30.QueueDialPinPath

/-! Compute the next visit only after learning the head bit. The calculation stays strictly in the future even when changing the offset of the tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Tone
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {p : CTS.Program} {w : Word}

theorem margin {j d q r : Nat} {b : Bool} {a : Word}
    (z : lapse (2^j) q b a d r) :
    unit j+lead (j+3)<d := by
  obtain ⟨u,k,h,_,rfl⟩ := z
  rw [(Gauge.measured ..).mp h]
  have g := near (j+3)
  rw [unit,show j+3+1=j+4 by omega,Nat.pow_add] at g
  have h₀ := Nat.two_pow_pos j
  rw [unit,Nat.pow_succ,price]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem ready {n t r : Nat} (h : here p w n t r) : lead (3*n)≤t := by
  cases n with
  | zero =>
    obtain ⟨rfl,_⟩ := h
    exact Nat.le_trans (near 0) (by decide)
  | succ n =>
    obtain ⟨s,q,b,d,_,_,z,rfl⟩ := h
    have f := margin z
    rw [show 3*(n+1)=3*n+3 by omega]
    omega

def jump (j q : Nat) (b : Bool) (a : Word) (s t r : Nat) :=
  ∃d,lapse (2^j) q b a d r ∧ t+lead (j+3)=s+lead j+d

theorem ordered {j q r s t : Nat} {b : Bool} {a : Word} (f : jump j q b a s t r) :
    s+unit j<t := by
  obtain ⟨d,z,k⟩ := f
  have h := margin z
  omega

def visits (p : CTS.Program) (x : Row) (size : Nat) : Nat → Nat → Nat → Prop
  | 0,t,r => t+lead 0=4 ∧ r=2^(3*size)
  | n+1,t,r =>
    ∃s q b,visits p x size n s q ∧ readAt x s (3*n)=some b ∧
      jump (3*n) q b (production p (3*n) b) s t r

theorem consecutive {x : Row} {n size t r : Nat} (h : visits p x size (n+1) t r) :
    ∃s q,visits p x size n s q ∧ raw x s (3*n)=false ∧ s+unit (3*n)<t := by
  obtain ⟨s,q,b,f,g,l⟩ := h
  refine ⟨s,q,f,?_,ordered l⟩
  cases e : raw x s (3*n)
  · rfl
  rw [readAt,e] at g
  contradiction

theorem agrees (p : CTS.Program) (w : Word) (n t r : Nat) :
    visits p (seed w) w.length n t r ↔ here p w n (t+lead (3*n)) r := by
  induction n generalizing t r with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1)=3*n+3 by omega]
    constructor
    · rintro ⟨s,q,b,f,g,d,l,e⟩
      have z := (ih s q).mp f
      rw [same (sound p w _ _ _ z).2.1] at g
      exact ⟨_,_,_,_,z,g,l,e⟩
    rintro ⟨a,q,b,d,f,g,l,e⟩
    obtain ⟨s,h⟩ := Nat.exists_eq_add_of_le (ready f)
    rw [Nat.add_comm] at h
    subst a
    exact ⟨s,q,b,(ih s q).mpr f,(same (sound p w _ _ _ f).2.1).trans g,d,l,e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Tone
