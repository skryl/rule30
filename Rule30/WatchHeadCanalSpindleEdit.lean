import Rule30.WatchHeadCanalSpindleAlarm

/-! A diagnostic edit changes one actual cell on a moving ray once.
Both the ordinary prefix and the altered suffix count toward the
detector history. The oscillator is never reset at the splice. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
open Watched.Control.Seven.Edge
open Sound

def altered (s : Case) (d r : Nat) := flip (run (start s) d) (1+↑(r+d:Nat))
def history (s : Case) (d r t : Nat) :=
  if t<d then run (start s) t else run (altered s d r) (t-d)
def Intact (s : Case) (d r : Nat) := ∀t,face (history s d r t)=beat t
def changeAt (ok : Nat → Nat → Bool) (s : Case) (d r : Nat) :=
  inspect (fun t z => ok t (z ^^^2^(r+d))) d 0 (fuel s)
def checkOff (s : Case) (d r k : Nat) := changeAt (inspect sleeps (k-d)) s d r

variable {s : Case} {d r k : Nat}

theorem Intact.safe (a : Intact s d r) (t : Nat) :
    ¬alarmBit.fires (history s d r t) ∧ history s d r (t+13) 0=history s d r t 0 :=
  ⟨fun h => ordinary t ((a t).symm.trans ((alarmBit_iff _).mp h)),
    congrArg (fun x => x.2.2.2) ((a _).trans ((Sound.period t).trans (a _).symm))⟩

theorem changed {ok : Nat → Nat → Bool} (h : changeAt ok s d r=true) :
    (∀i<d,face (history s d r i)=beat i) ∧
    ∃z,ok d z=true ∧ altered s d r=lay 0 d z := by
  obtain ⟨a,y,e,p⟩ := inspected h 0
  simp only [Nat.zero_add] at e p
  constructor
  · intro i l
    rw [history,if_pos l]
    simpa only [Nat.zero_add] using Sound.normal (a.1 i l).1
  refine ⟨_,e,?_⟩
  rw [altered,start,p]
  exact complement 0 d y (r+d)

theorem intact (h : checkOff s d r k=true) : Intact s d r := by
  obtain ⟨a,z,e,p⟩ := changed h
  have b := Canal.silent e 0
  have f (i : Nat) : Lower (run (lay 0 d z) i) 0 (d+i) := by
    induction i with
    | zero => exact lower _ _ _
    | succ j ih => exact ih.next (by simpa using b 0 j)
  intro t
  by_cases l : t<d
  · exact a _ l
  rw [history,if_neg l,p]
  have g := Sound.normal (f (t-d))
  rwa [Nat.add_sub_cancel' (by omega : d≤t)] at g

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false

def editLock : Case → Nat
  | .one true => 416
  | .pair false true => 169
  | .pair true true => 260
  | .triple false false true => 1066
  | .triple false true false => 286
  | .triple false true true => 91
  | .triple true false false => 494
  | .triple true false true => 1638
  | .triple true true false => 676
  | .triple true true true => 585
  | _ => 0

theorem veto (s : Case) (h : positive s=true) : Intact s (contact s) (ray s) := by
  apply intact (k:=editLock s)
  cases s with
  | empty => first | decide +kernel | cases h
  | one a => cases a <;> first | decide +kernel | cases h
  | pair a b => cases a <;> cases b <;> first | decide +kernel | cases h
  | triple a b c => cases a <;> cases b <;> cases c <;> first | decide +kernel | cases h

theorem chain (c : Bool) :
    Intact (mixed c) 0 33 ∧ Intact (mixed c) 65 32 ∧ Intact (mixed c) 71 30 ∧
    Intact (mixed c) (if c then 331 else 83) 29 := by
  cases c
  · exact ⟨intact (k:=273) (by decide +kernel),intact (k:=494) (by decide +kernel),
      intact (k:=468) (by decide +kernel),veto (mixed false) rfl⟩
  exact ⟨intact (k:=143) (by decide +kernel),intact (k:=468) (by decide +kernel),
    intact (k:=624) (by decide +kernel),veto (mixed true) rfl⟩

theorem generated (c : Bool) :
    Intact (mixed c) 65 29 ∧ Intact (mixed c) 71 29 ∧ Intact (mixed c) 83 29 := by
  cases c
  · exact ⟨intact (k:=390) (by decide +kernel),intact (k:=468) (by decide +kernel),
      veto (mixed false) rfl⟩
  exact ⟨intact (k:=650) (by decide +kernel),intact (k:=533) (by decide +kernel),
    intact (k:=702) (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
