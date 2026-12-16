import Rule30.WatchHeadCanalWelcomeTrace

/-! Watch site 73 for five consecutive zeros, without an
external timer. A second qualified event rises 26 ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
open Quick.Seven.Library
open Tow.Chime (beat)

def five (f : Nat → Bool) (s : Nat) :=
  f s=false ∧ f (s+1)=false ∧ f (s+2)=false ∧ f (s+3)=false ∧ f (s+4)=false

def line (x : Row) := fun s => run x s 73
def seen (x : Row) := ∃s, five (line x) s
def quiet (x : Row) := ∀s,line x s=field s 73

def edge (t : Nat) := (95-25*(↑t:Int))%137=0

structure Arrival (x : Row) (t : Nat) : Prop where
  clear : ∀s<t,line x s=field s 73
  phase : edge t
  packet : Steer.Present (run x t) 95 false

variable {x : Row} {t : Nat}

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

theorem absent (s : Nat) : ¬five (fun r => field r 73) s := by
  have h : ∀u : Fin 137,¬(Steer.base (↑u.val)=false ∧ Steer.base (↑u.val-25)=false ∧
      Steer.base (↑u.val-50)=false ∧ Steer.base (↑u.val-75)=false ∧
      Steer.base (↑u.val-100)=false) := by decide +kernel
  intro e
  apply h ⟨((73-25*(↑s:Int))%137).toNat,by omega⟩
  simp only [five,field,Steer.wall,Steer.base] at e ⊢
  refine ⟨Eq.trans ?_ e.1,Eq.trans ?_ e.2.1,Eq.trans ?_ e.2.2.1,
    Eq.trans ?_ e.2.2.2.1,Eq.trans ?_ e.2.2.2.2⟩ <;> congr 2 <;> omega

theorem silent (h : quiet x) : ¬seen x := by
  rintro ⟨s,u⟩
  rw [show line x=(fun r => field r 73) from funext h] at u
  exact absent _ u

theorem Arrival.near (h : Arrival x t) (r : Nat) :
    field (t+r)=Steer.wall (95+25*↑r) := by
  have e := h.phase
  unfold edge at e
  funext i
  unfold field Steer.wall Steer.base
  congr 2
  omega

theorem Arrival.trace (h : Arrival x t) (r : Nat) (l : r<73) :
    line x (t+r)=(field (t+r) 73 ^^ Trace.noise r) := by
  rw [line,run_add,h.near]
  by_cases k : r<65
  · exact Trace.single (k:=1) h.packet k (.inl (by decide))
  have p : Steer.Present (run (run x t) 65) 76 false := h.packet.next
  have d := Trace.single (k:=0) (t:=r-65) p (by omega) (.inr (by omega))
  rw [←run_add,Nat.add_sub_of_le (by omega : 65≤r)] at d
  apply d.trans
  have e : Trace.flip 0 (r-65)=false ∧ Trace.noise r=false := by
    unfold Trace.flip Trace.noise
    simp only [true_or,↓reduceIte,decide_eq_false_iff_not]
    omega
  rw [e.1,e.2]
  unfold Steer.wall Steer.base
  congr 3
  omega

theorem Arrival.before (h : Arrival x t) (s : Nat) (l : s<t+44) :
    line x s=field s 73 := by
  by_cases e : s<t
  · exact h.clear _ e
  rw [show s=t+(s-t) by omega,h.trace _ (by omega),Trace.noise,
    decide_eq_false (by omega),Bool.xor_false]

theorem Arrival.first (h : Arrival x t) :
    five (line x) (t+43) ∧ ∀s<t+43,¬five (line x) s := by
  have d : ∀r : Fin 7, (Steer.wall (95+25*↑(41+r.val:Nat)) 73 ^^
      Trace.noise (41+r.val))=decide (r.val<2) := by decide +kernel
  have f (r : Nat) (l : r<7) :
      line x (t+(41+r))=decide (r<2) := by
    rw [h.trace _ (by omega),h.near]
    exact d ⟨r,l⟩
  constructor
  · exact ⟨f 2 (by decide),f 3 (by decide),f 4 (by decide),f 5 (by decide),f 6 (by decide)⟩
  intro s l u
  by_cases e : s+4<t+44
  · apply absent s
    exact ⟨(h.before s (by omega)).symm.trans u.1,
      (h.before _ (by omega)).symm.trans u.2.1,
      (h.before _ (by omega)).symm.trans u.2.2.1,
      (h.before _ (by omega)).symm.trans u.2.2.2.1,
      (h.before _ (by omega)).symm.trans u.2.2.2.2⟩
  have a : line x (t+42)=true := f 1 (by decide)
  rcases (show s=t+42 ∨ s+1=t+42 ∨ s+2=t+42 by omega) with p|p|p
  · rw [←p,u.1] at a
    cases a
  · rw [←p,u.2.1] at a
    cases a
  rw [←p,u.2.2.1] at a
  cases a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
