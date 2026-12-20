import Rule30.BobbinRelayRailProfileAdvance
import Rule30.BobbinRelayRailProfileBoot

/-!
One generated bit is hidden through arbitrarily many ordinary register
updates. Its value is carried by a repeating sixteen-layer profile,
while the visible five-state controller follows a common trajectory.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
open RingScan Shadow.Control
set_option Elab.async false

def input (y : Bool) (s : Tape) :=
  Rec.concat (register false (Contact.wire y (!y))) 36 (Contact.instruction s)

def start (y v : Bool) (s : Tape) := replace (passes (input y s) 3) 37 v

theorem ready (y : Bool) (s : Tape) :
    Contact.Ready (input y s) 36 (Contact.wire y (!y)) (Contact.instruction s) := by
  have h : Holds (input y s) 0 (Contact.wire y (!y)) := by
    refine ⟨false,fun i l => ?_⟩
    rw [Nat.zero_add]
    exact if_pos l
  exact ⟨h.carries,Rec.tail _ _ _⟩

theorem lower (y : Bool) (s : Tape) (i : Nat) (l : i<72) : input y s i=first y i := by
  rw [(data y false i l).1,input,Rec.concat,Rec.concat]
  split
  · rfl
  exact if_pos (by omega : i-36<36)

theorem write (y : Bool) (s : Tape) :
    input y s 37=true ∧ passes (input y s) 3 37=y :=
  ⟨(lower _ _ _ (by decide)).trans (generated y).1,
    (Hidden.triple (lower y s) (by decide)).trans (generated y).2⟩

theorem ordinary (y : Bool) (s : Tape) : start y y s=passes (input y s) 3 := by
  funext i
  rw [start,replace];split
  · subst i;exact (write y s).2.symm
  rfl

theorem init (y v : Bool) (s : Tape) : Carries (start y v s) 72 (boot0 y v) s := by
  constructor
  · have e (i : Nat) (l : i<72) : start y v s i=record y v i := by
      rw [start,←(data y v i l).2,replace,replace,Hidden.triple (lower y s) l]
    exact (launch e 16).trans (route y v)
  · have e : drop (start y v s) 72=drop (passes (input y s) 3) 72 := by
      funext i
      exact if_neg (by omega : 72+i≠37)
    exact e.trans (Contact.produced (ready y s)).2

theorem warmup (y v : Bool) (s : Tape) :
    Carries (passes (start y v (blank 4 s)) 12) 216 (even v) s := by
  obtain ⟨a,b,c,d⟩ := heads y v
  have t₀ := init y v (blank 4 s)
  have t₁ := (transition (s:=blank 3 s) t₀ a (fun q => (boot y v q).1)).2
  have t₂ := (transition (s:=blank 2 s) t₁ b (fun q => (boot y v q).2.1)).2
  have t₃ := (transition (s:=blank 1 s) t₂ c (fun q => (boot y v q).2.2.1)).2
  exact (transition (s:=s) t₃ d (fun q => (boot y v q).2.2.2)).2

def count (n : Nat) := 4*n+5
def depth (n : Nat) := 3*count n
def cut (n : Nat) := 72+36*count n

def held (y v : Bool) (n : Nat) (s : Tape) :=
  passes (start y v (blank (count n) s)) (depth n)

theorem hold (y v : Bool) (n : Nat) (s : Tape) :
    Carries (held y v n s) (cut n) (odd v) s := by
  have h := warmup y v (blank (4*n) (packed false s))
  have e := (between (repeatFour n h)).2
  rw [←passes_add,←passes_add,←blankAdd,show 12+(12*n+3)=depth n by unfold depth count;omega,
    show 216+144*n+36=cut n by unfold cut count;omega] at e
  rw [held,show count n=(4+4*n)+1 by unfold count;omega,blankAdd]
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
