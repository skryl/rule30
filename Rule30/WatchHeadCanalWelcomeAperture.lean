import Rule30.WatchHeadCanalLandingResult

/-! At an intact 137-tick oscillator, a single missing high can
force a two-cell packet. No phase or value is supplied to the
right of the watched column. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
open Quick.Seven.Library
open Packet (Has)

def field (r : Nat) := Steer.wall (25*↑r)
def intact (x : Row) (j : Int) (r : Nat) := ∀i<j,run x r i=field r i
def openAt (j : Int) (r : Nat) := field r (j-1)=false
def agrees (x : Row) (j : Int) (r : Nat) := openAt j r → run x r j=field r j

theorem keeps {x : Row} {j : Int} {s : Nat} (h : intact x j s) (t : Nat) (l : s≤t)
    (a : ∀r,s≤r → r<t → agrees x j r) : intact x j t := by
  induction t with
  | zero => rw [show s=0 by omega] at h;exact h
  | succ t ih =>
    by_cases z : s=t+1
    · rw [z] at h
      exact h
    have p := ih (by omega) (fun r e b => a r e (by omega))
    intro i hi
    have e : field (t+1)=Rule30.step (field t) := by
      rw [field,field,Steer.step_wall,show 25*↑(t+1:Nat)=(25:Int)*↑t+25 by omega]
    rw [e,run,Rule30.step,Rule30.step,p _ (by omega),p _ hi]
    by_cases l : i+1<j
    · rw [p _ l]
    rw [show i+1=j by omega]
    cases f : field t i with
    | true => simp [localRule]
    | false =>
      have k : openAt j t := by rw [openAt,show j-1=i by omega,f]
      rw [a _ (by omega) (by omega) k]

def phase (j : Int) (t : Nat) := (j-25*↑t)%137=71

structure Admit (x : Row) (j : Int) (t : Nat) : Prop where
  west : intact x j (t-3)
  old : 3≤t
  earlier : ∀r,t-3≤r → r<t → agrees x j r
  due : phase j t
  low : run x t j=false

structure Hit (x : Row) (j : Int) : Prop where
  lower : ∀i<j,x i=Steer.wall (j+66) i
  flag : Has x j 2 2

variable {x : Row} {j : Int} {t : Nat}

theorem phases (e : phase j t) (a : 3≤t) :
    field (t-3) (j-1)=false ∧ field (t-3) j=true ∧
    field (t-2) (j-1)=true ∧ field (t-1) (j-1)=true ∧
    field t (j-1)=false ∧ field t j=true := by
  have h : Steer.base 8=false ∧ Steer.base 9=true ∧ Steer.base 120=true ∧
      Steer.base 95=true ∧ Steer.base 70=false ∧ Steer.base 71=true := by decide +kernel
  unfold phase at e
  unfold field Steer.wall Steer.base at *
  refine ⟨Eq.trans ?_ h.1,Eq.trans ?_ h.2.1,Eq.trans ?_ h.2.2.1,Eq.trans ?_ h.2.2.2.1,
    Eq.trans ?_ h.2.2.2.2.1, Eq.trans ?_ h.2.2.2.2.2⟩ <;> congr 2 <;> omega

theorem coincides (e : phase j t) : field t=Steer.wall (j+66) := by
  funext i
  unfold phase at e
  unfold field Steer.wall Steer.base
  congr 2
  omega

theorem Admit.hit (h : Admit x j t) : Hit (run x t) j := by
  have a := h.old
  obtain ⟨b,c,d,e,_,_⟩ := phases h.due a
  have w (r : Nat) (k : t-3≤r) (l : r≤t) := keeps h.west r k (fun s b q => h.earlier s b (by omega))
  have f : run x (t-3) j=true := (h.earlier _ (by omega) (by omega) b).trans c
  have g : run x (t-2) j=true := by
    rw [show t-2=t-3+1 by omega,run,Rule30.step,w _ (by omega) (by omega) _ (by omega),b,f]
    rfl
  have y : run x (t-1) j=false := by
    rw [show t-1=t-2+1 by omega,run,Rule30.step,w _ (by omega) (by omega) _ (by omega),d,g]
    rfl
  have u := h.low
  conv at u => lhs;arg 2;rw [show t=t-1+1 by omega]
  rw [run,Rule30.step,w _ (by omega) (by omega) _ (by omega),e,y] at u
  have v : run x (t-1) (j+1)=true := by
    cases o : run x (t-1) (j+1)
    · rw [o] at u
      cases u
    rfl
  have p : run x t (j+1)=true := by
    conv => lhs;arg 2;rw [show t=t-1+1 by omega]
    rw [run,Rule30.step,show j+1-1=j by omega,y,v]
    rfl
  constructor
  · rw [←coincides h.due]
    exact w _ (by omega) (Nat.le_refl _)
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [Int.natCast_zero,Int.add_zero,h.low]
    decide
  rw [Int.natCast_one,p]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
