import Rule30.TrackFlagSlateLate

/-! A block is either entirely present or entirely absent.
Consequently a finite receiver cannot combine a prefix of one
rectangle with a suffix of another. -/
namespace Rule30.TrackFlag.Slate
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (body)
set_option Elab.async false
set_option maxHeartbeats 2400000

def matchAt (q : Nat) (w : Word) (e : Nat) := enabled q e ∧ ask e=body w
instance (q : Nat) (w : Word) (e : Nat) : Decidable (matchAt q w e) := by
  unfold matchAt
  infer_instance

def send (q : Nat) (w : Word) (e : Nat) (s : Pipe p) :=
  if matchAt q w e then feed s (signal e) else (s,false)

def memory (p : CTS.Program) (q : Nat) (w : Word) : Nat → Pipe p
  | 0 => ready (init p)
  | e+1 => (send q w e (memory p q w e)).1

def alarm (p : CTS.Program) (q : Nat) (w : Word) (e : Nat) :=
  (send q w e (memory p q w e)).2

variable {p : CTS.Program} {q a i e : Nat} {w : Word}

theorem confirmed (h : alarm p q w e=true) : matchAt q w e := by
  by_cases f : matchAt q w e
  · exact f
  simp [alarm,send,f] at h

theorem live (p : CTS.Program) (g : block q a) (h : ask a=body w) :
    channel (side a) (ticket a) (fun j => memory p q w (a+j)) (fun j => alarm p q w (a+j)) := by
  intro i l
  obtain ⟨u,_,_,k,r,_⟩ := stable g (i:=i) l
  have b : matchAt q w (a+i) := ⟨u,k.trans h⟩
  dsimp only
  rw [←Nat.add_assoc,memory,alarm,send,if_pos b,r]

theorem silent (p : CTS.Program) (g : block q a) (h : ask a≠body w) (l : i≤width a) :
    memory p q w (a+i)=memory p q w a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have y := stable g (i:=i) (by omega)
    have b : ¬matchAt q w (a+i) := fun f => h (y.2.2.2.1.symm.trans f.2)
    rw [←Nat.add_assoc,memory,send,if_neg b]
    exact ih (by omega)

theorem clear (p : CTS.Program) (w : Word) (e : Nat) (v : enabled q e → e%width e=0) :
    memory p q w e=ready (memory p q w e).core := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => rfl
    | succ e =>
      by_cases u : enabled q e
      · obtain ⟨a,g,l,h⟩ := cover u
        have z : e+1=a+width a := by
          by_cases c : e+1-a<width a
          · have f := stable g c
            rw [show a+(e+1-a)=e+1 by omega] at f
            have r := v f.1
            omega
          omega
        have r := ih a (by omega) (fun _ => g.2)
        rw [z]
        by_cases b : ask a=body w
        · exact aligned (live p g b) r (Nat.le_refl _)
        rw [silent p g b (Nat.le_refl _)]
        exact r
      have z : ¬matchAt q w e := fun f => u f.1
      rw [memory,send,if_neg z]
      exact ih e (by omega) (fun f => False.elim (u f))

theorem event (p : CTS.Program) (g : block q a) (h : ask a=body w) (l : i<width a) :
    alarm p q w (a+i)=true ↔ i+1=width a ∧ accepts p (side a) (ticket a) :=
  received (live p g h) (clear p w a (fun _ => g.2)) (positive a) i l

theorem noFalse (h : alarm p q w e=true) : Halts CTS.next CTS.halted (CTS.initial p w) := by
  obtain ⟨u,f⟩ := confirmed h
  obtain ⟨a,g,l,k⟩ := cover u
  have i : e-a<width a := by omega
  have c : a+(e-a)=e := by omega
  have r : ask a=body w := (stable g i).2.2.2.1.symm.trans (by rwa [c])
  have y := ((event p g r i).mp (by rwa [c])).2
  exact square p w r (tight a) y

theorem result (p : CTS.Program) (q : Nat) (w : Word) (cut : Nat) :
    (∃e,cut<e ∧ alarm p q w e=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨e,_,h⟩
    exact noFalse h
  intro h
  obtain ⟨a,l,g,d,z⟩ := late p w q cut h
  have m := length a
  exact ⟨a+(width a-1),by omega,(event p g d (by omega)).mpr ⟨by omega,z⟩⟩

end Rule30.TrackFlag.Slate
