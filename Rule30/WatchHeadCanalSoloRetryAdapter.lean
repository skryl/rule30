import Rule30.WatchHeadCanalSoloRetryVeto

/-! A fixed western plate and a 58-cell strip at one chosen visit.
At the right edge the data cell belongs to the original source. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Gate (port entry bound)

def start (t n : Nat) : Int := port t n-21
def shift (x : Row) : Row := fun i => x (i-37)

def dock (t n : Nat) (x : Row) : Row := fun i =>
  if i<start t n then Steer.wall (start t n) i
  else if i<port t n+37 then
    (program true false false false).testBit (i-start t n).toNat
  else x i

def board (t n : Nat) (x : Row) :=
  Steer.Back.repair (shift x) t (port t n+36) (dock t n (run (shift x) t))

variable (t n : Nat) (x : Row)

theorem space :
    ↑t<Gate.bound t n ∧ 137≤start t n ∧ (start t n-25*↑t)%137=0 := by
  obtain ⟨u,v,w⟩ := Gate.length t n
  unfold start Gate.port at *
  omega

theorem translate (r : Nat) (i : Int) : run (shift x) r i=run x r (i-37) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

private theorem matching :
    ∀i>port t n+36,dock t n (run (shift x) t) i=run (shift x) t i := by
  intro i hi
  rw [dock,if_neg (by unfold start;omega),if_neg (by omega)]

theorem restore : run (board t n x) t=dock t n (run (shift x) t) :=
  (Steer.Back.restore (matching t n x)).1

theorem upper (i : Int) (h : entry t n+37≤i) : board t n x i=x (i-37) :=
  (Steer.Back.restore (matching t n x)).2 0 (by omega) i (by unfold entry at h;omega)

theorem lower (i : Int) (h : i<Gate.bound t n) : board t n x i=Steer.wall 0 i := by
  have g := Steer.Back.lower (s:=start t n) (l:=start t n)
    (matching t n x) (fun j hj => if_pos hj) i (by unfold start;unfold Gate.bound at h;omega)
  have q := (space t n).2.2
  rw [board,g]
  unfold Steer.wall Steer.base;congr 2;omega

theorem rays (r : Nat) (i : Int) (l : entry t n+37+↑r≤i) :
    run (board t n x) r i=run x r (i-37) := by
  rw [←translate]
  exact light_cone (fun j lo _ => upper t n x j (by omega))

theorem pad :
    Prefix (run (board t n x) t) (start t n) 59
      (program true false false (run x t (port t n))) := by
  rw [restore]
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i hi
  rw [dock,if_neg (by omega)]
  by_cases e : i<58
  · have g : ∀v,∀u : Fin 58,(program true false false v).testBit u.val=
        (program true false false false).testBit u.val := by decide +kernel
    rw [if_pos (by unfold start;omega),show (start t n+↑i-start t n).toNat=i by omega]
    exact g _ ⟨i,e⟩
  have h : i=58 := by omega
  rw [h,if_neg (by unfold start;omega),translate,show start t n+↑(58:Nat)-37=port t n by
    unfold start;omega]
  exact (show ∀v,(program true false false v).testBit 58=v by decide +kernel) _

theorem waiting (h : run x t (port t n)=true) :
    ∀r,run (board t n x) r 0=beatAt 0 r 0 := by
  intro r
  by_cases c : r<t
  · have g := (space t n).1
    rw [beatAt,←Steer.run_wall]
    exact light_cone (fun i _ _ => lower t n x i (by omega))
  have z := pad t n x
  rw [h] at z
  have q := quiet z (by have := (space t n).2.1;omega) (r-t)
  rw [←run_add,show t+(r-t)=r by omega] at q
  have w := (space t n).2.2
  rw [q]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem admitted : Alarm (board t n x) ↔ run x t (port t n)=false := by
  constructor
  · intro e
    cases h : run x t (port t n)
    · rfl
    exact False.elim (Armed.quiet (waiting t n x h) e)
  intro h
  apply later (t:=t)
  rw [station (pad t n x) (space t n).2.1,h]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
