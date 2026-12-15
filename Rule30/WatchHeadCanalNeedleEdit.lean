import Rule30.WatchHeadCanalNeedleAlarm

/-! A diagnostic edit changes one actual cell on a moving ray once.
Both the ordinary prefix and the altered suffix count toward the
detector history. The oscillator is never reset at the splice. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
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

theorem veto (s : Case) (h : positive s=true) : Intact s (contact s) (ray s) := by
  cases s with
  | empty | zero | one => cases h
  | pair a b =>
    cases a <;> cases b
    · cases h
    · exact intact (k:=182) (by decide +kernel)
    · exact intact (k:=949) (by decide +kernel)
    exact intact (k:=702) (by decide +kernel)

theorem chain :
    Intact (.pair true false) 0 43 ∧ Intact (.pair true false) 82 41 ∧
    Intact (.pair true false) 94 40 ∧ Intact (.pair true false) 118 36 :=
  ⟨intact (k:=364) (by decide +kernel),intact (k:=1066) (by decide +kernel),
   intact (k:=585) (by decide +kernel),veto (.pair true false) rfl⟩

theorem generated :
    Intact (.pair true false) 82 36 ∧ Intact (.pair true false) 94 36 :=
  ⟨intact (k:=546) (by decide +kernel),intact (k:=546) (by decide +kernel)⟩

theorem released :
    (∀i<649,face (history .one 42 41 i)=beat i) ∧ beat 649=(false,false,true,true) ∧
    face (history .one 42 41 649)=(false,false,true,false) := by
  have h : changeAt (inspect firesAt 606) .one 42 41=true := by decide +kernel
  obtain ⟨a,z,e,p⟩ := changed h
  obtain ⟨b,_⟩ := inspected e 0
  have f (i : Nat) (l : i≤606) : Lower (run (lay 0 42 z) i) 0 (42+i) := by
    rcases Nat.lt_or_eq_of_le l with u|rfl
    · exact (b.1 _ u).1
    exact b.2
  refine ⟨?_,by decide +kernel,?_⟩
  · intro i l
    by_cases u : i<42
    · exact a _ u
    rw [history,if_neg u,p]
    have g := Sound.normal (f (i-42) (by omega))
    rwa [Nat.add_sub_cancel' (by omega : 42≤i)] at g
  rw [history,if_neg (by decide),p]
  exact disturbed (f 606 (by decide)) (fire e).1 (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
