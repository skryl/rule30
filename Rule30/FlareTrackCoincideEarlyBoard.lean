import Rule30.FlareTrackCoincideEarlyPins

/-! One complemented copy of each input at distinct locations, and an exact replay certificate through either the release or a permanent low state. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide.Early
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (pre pre_bit zeroes zeroes_bit full full_bit)
set_option Elab.async false
variable {x : Row} {m t i n z : Nat} {b : Bool}

variable {u d : Nat} {A B : Nat → Nat}

def seed (a b : Bool) := 0x3827e7 ||| (if a then 0 else 2^16) ||| (if b then 0 else 2^14)
def install (m : Nat) (a b : Bool) := board m (seed a b)

theorem pins (m : Nat) (a b : Bool) :
    install m a b (siteAt m+16)=(!a) ∧ install m a b (siteAt m+14)=(!b) := by
  simp only [install,board,if_neg (show ¬siteAt m+16<siteAt m by omega),
    if_neg (show ¬siteAt m+14<siteAt m by omega),
    show (siteAt m+16-siteAt m).toNat=16 by omega,show (siteAt m+14-siteAt m).toNat=14 by omega]
  cases a <;> cases b <;> decide

theorem shared (m : Nat) (a b c d : Bool) (i : Int) (l : i≠siteAt m+16) (r : i≠siteAt m+14) :
    install m a b i=install m c d i := by
  unfold install board
  split
  · rfl
  have g : ¬16=(i-siteAt m).toNat := by omega
  have h : ¬14=(i-siteAt m).toNat := by omega
  rw [seed,seed,Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,Nat.testBit_or]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [if_true,if_false,Bool.false_eq_true,Nat.testBit_zero,Nat.testBit_two_pow,decide_eq_false g,decide_eq_false h] <;> simp

def digit (z : Nat) := (z.testBit 6).toNat+2*((walk z 1).testBit 6).toNat+
    4*(!((walk z 3).testBit 4)).toNat

def measure (z i : Nat) := digit (source z i)

theorem codeAt (e : ready.testBit (z%65536)=true) (u : ∀j<i,measured z j≠7) (m : Nat) :
    code (run (board m z) (11*i)) m=measure z i := by
  obtain ⟨g,p⟩ := standing e u m
  have a := path g p (by decide : 1≤11)
  have b := path g p (by decide : 3≤11)
  rw [code,left,middle,third,measure,digit,←p 6,←a 6,←b 4]
  rfl

theorem base (a b : Bool) : ready.testBit (seed a b%65536)=true := by cases a <;> cases b <;> decide

theorem clean (a b : Bool) : ∀j<4,measured (seed a b) j≠7 := by
  have t : ∀a b,∀i:Fin 4,measured (seed a b) i.val≠7 := by decide +kernel
  exact fun i h => t _ _ ⟨i,h⟩

theorem startup (m : Nat) (a b : Bool) :
    Armed (install m a b) m ∧ ∀j<4,¬high (run (install m a b) (11*j)) m := by
  refine ⟨installed m _ (base a b),?_⟩
  intro i e
  rw [allThree,install,record (base a b) (fun j h => clean a b j (by omega)) m]
  exact clean a b i e

set_option maxRecDepth 5000 in
private theorem release :
    measured (seed false false) 4=7 ∧ measure (seed false false) 4=7 ∧
    ready.testBit (source (seed false false) 5%65536)=false := by decide +kernel

set_option maxRecDepth 10000 in
theorem limit (h : openAt (install m false false) m (4+i)) :
    i=0 ∧ code (run (install m false false) (11*(4+i))) m=7 := by
  have e : i=0 := by
    by_cases a : 5≤4+i
    · obtain ⟨r,v⟩ := standing (base false false) (clean false false) m
      have v' := path r v (by decide : 11≤11)
      rw [←run_add] at v'
      have e := (h 5 a).2
      rw [install,Rounds.packed v'] at e
      exact False.elim (Bool.false_ne_true (release.2.2.symm.trans e))
    omega
  subst i
  exact ⟨rfl,(codeAt (base false false) (clean false false) m).trans release.2.1⟩

theorem detected (m : Nat) :
    Column.initialPair (install m false false) (291+286*m) ∧
    Column.Heartbeat.breaks (install m false false) (292+286*m) :=
  observed (base false false) (clean false false) release.1 m

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide.Early
