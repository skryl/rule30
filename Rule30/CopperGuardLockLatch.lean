import Rule30.CopperGuardLockMonitor

/-!
The receiver advances its own parity bit. The first complete-window
event closes an irreversible latch. A later event cannot reverse a
silent decision. This is a finite observer, not an extra Rule 30 gate.
-/
namespace Rule30.Copper.GuardLock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)


variable (p : Program)
structure Reader (p : Program) where
  window : Window p
  even : Bool
  verdict : Option Bool

def feed (r : Reader p) (b : Bool) : Reader p :=
  let y := push p b r.window
  let e := !r.even
  ⟨y,e,if r.verdict.isSome then r.verdict else if check p y then some e else none⟩

def read (F : Film) : Nat → Reader p
  | 0 => ⟨fun _ => none,true,none⟩
  | t+1 => feed p (read F t) (F (t+1) 0)

def Verdict (F : Film) (t : Nat) := (read p F t).verdict
def Fires (F : Film) := ∃t,Verdict p F t=some true

theorem fields (F : Film) (t : Nat) :
    (read p F t).window=history p F t ∧ (read p F t).even=decide (t%2=0) := by
  induction t with
  | zero => exact ⟨by funext k;simp [read,history],rfl⟩
  | succ t ih =>
    simp only [read,feed,ih.1,ih.2,update,true_and]
    cases h : decide (t%2=0) <;> simp at * <;> omega

theorem next (F : Film) (t : Nat) :
    Verdict p F (t+1)=if (Verdict p F t).isSome then Verdict p F t else
      if check p (history p F (t+1)) then some (decide ((t+1)%2=0)) else none := by
  have e : Verdict p F (t+1)=if (Verdict p F t).isSome then Verdict p F t else
    if check p (read p F (t+1)).window then some (read p F (t+1)).even else none := rfl
  rw [e,(fields _ _ _).1,(fields _ _ _).2]

theorem dark (F : Film) {t : Nat} (h : ∀u,span p<u → u≤t → ¬Bell p F u) :
    Verdict p F t=none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next,ih (fun u m n => h u m (by omega)),if_neg (by decide),
      if_neg (fun z => h _ ((checked _ _ _).mp z).1 (Nat.le_refl _) ((checked _ _ _).mp z).2)]

theorem keep (F : Film) {t u : Nat} {b : Bool} (e : Verdict p F t=some b) (h : t≤u) :
    Verdict p F u=some b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact e
  | succ k ih => rw [←Nat.add_assoc,next,ih (by omega),if_pos (by rfl)]

theorem locked (F : Film) {t : Nat} (l : span p<t) (h : Bell p F t ∧ ∀u,span p<u → u<t → ¬Bell p F u) :
    Verdict p F t=some (decide (t%2=0)) ∧ (Fires p F ↔ t%2=0) := by
  have a (u : Nat) (v : u<t) : Verdict p F u=none :=
    dark _ _ fun k l z => h.2 k l (by omega)
  have e : Verdict p F t=some (decide (t%2=0)) := by
    cases t with
    | zero => omega
    | succ j =>
      rw [next,a _ (by omega),if_neg (by decide),if_pos ((checked _ _ _).mpr ⟨l,h.1⟩)]
  refine ⟨e,?_,fun v => ⟨_,by rw [e,v];rfl⟩⟩
  rintro ⟨k,z⟩
  by_cases g : k<t
  · rw [a k g] at z;contradiction
  rw [keep p F e (by omega),Option.some.injEq,decide_eq_true_eq] at z
  exact z

end Rule30.Copper.GuardLock
