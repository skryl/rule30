import Rule30.CouplerDualRim

/-! Four ways to extend each word in the exact physical trace language.
A five-symbol example separates one-step images from physical traces. -/
namespace Rule30.Coupler.Wicket.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x : Row} {a : Int} {t n m k : Nat}

variable {s v : Tape}

def Ending (a d e : Digit) : Prop :=
  (a=0 ∧ ((d=0 ∧ (e=0 ∨ e=2)) ∨ (d=1 ∧ (e=0 ∨ e=1)))) ∨
  (a=1 ∧ ((d=0 ∧ (e=0 ∨ e=2)) ∨ (d=2 ∧ (e=0 ∨ e=1)))) ∨
  (a=2 ∧ ((d=0 ∧ (e=0 ∨ e=1)) ∨ (d=2 ∧ (e=0 ∨ e=2))))

theorem ending : ∀a d e : Digit,
    Ending a d e ↔ ∃b c,combine a b=d ∧ combine b c=e := by
  have make : ∀a d e : Digit,Ending a d e →
      let b : Digit := if (d=0 ↔ a=2) then 0 else 1
      let c : Digit := if e=0 then 1 else 0
      combine a b=d ∧ combine b c=e := by unfold Ending;decide +kernel
  have test : ∀a b c : Digit,Ending a (combine a b) (combine b c) := by
    unfold Ending;decide +kernel
  intro a d e
  constructor
  · intro h
    exact ⟨_,_,make a d e h⟩
  rintro ⟨b,c,rfl,rfl⟩
  exact test a b c

theorem grammar (s : Tape) (n : Nat) :
    Possible s (n+2) ↔ ∃v,Possible v (n+1) ∧ Prefix (pass v) s n ∧
      Ending (v n) (s n) (s (n+1)) := by
  rw [oneStep]
  constructor
  · rintro ⟨v,f,g⟩
    exact ⟨v,f,fun t l => g t (by omega),
      (ending ..).mpr ⟨v (n+1),v (n+2),g n (by omega),g (n+1) (by omega)⟩⟩
  rintro ⟨v,f,g,h⟩
  obtain ⟨b,c,u,w⟩ := (ending ..).mp h
  let p : Tape := fun j => if j≤n then v j else if j=n+1 then b else c
  have q (j : Nat) (l : j≤n) : p j=v j := if_pos l
  refine ⟨p,f.ofPrefix (fun t e => (q t (by omega)).symm),?_⟩
  intro t l
  have y : p (n+1)=b := by simp [p] <;> omega
  have z : p (n+2)=c := by simp [p] <;> omega
  rcases (show t<n ∨ t=n ∨ t=n+1 by omega) with d|rfl|rfl
  · rw [pass,q _ (by omega),q _ (by omega)];exact g _ d
  · rw [pass,q _ (by omega),y,u]
  rw [pass,y,z,w]

def exception : Tape
  | 0 | 4 => 1
  | _ => 0

def candidate : Tape
  | 2 => 1
  | 3 => 2
  | _ => 0

theorem gap : Image exception 5 1 ∧ ¬Possible exception 5 := by
  constructor
  · have q : ∀t : Fin 5,pass candidate t.val=exception t.val := by decide +kernel
    exact ⟨candidate,fun i l => q ⟨i,l⟩⟩
  intro h
  obtain ⟨v,r⟩ := h.image 2
  have necessary : ∀a b c d e f : Digit,
      combine a b=1 → combine b c=0 → combine c d=0 → combine d e=0 →
      combine e f=1 → c=1 ∧ d=2 := by decide +kernel
  have impossible : ∀a b c : Digit,combine a b=1 → combine b c=2 → False :=
    by decide +kernel
  have k := necessary (pass v 0) (pass v 1) (pass v 2) (pass v 3) (pass v 4) (pass v 5)
    (r 0 (by decide)) (r 1 (by decide)) (r 2 (by decide))
    (r 3 (by decide)) (r 4 (by decide))
  exact impossible (v 2) (v 3) (v 4) k.1 k.2

end Rule30.Coupler.Wicket.Dual
