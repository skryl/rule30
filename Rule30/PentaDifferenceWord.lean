import Rule30.PentaTwistSignal

/-! A list of independently supplied pairs. The first sweep writes
exactly 18 digits per pair. Digit 9 is high iff the two inputs differ. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

abbrev Pair := Bool × Bool
abbrev Data := List Pair

def diff (p : Pair) := p.1 ^^ p.2
def errors (s : Data) := (s.map diff).count true

def control (p : Pair) : Word :=
  [false,true,true,true,true,false, false,p.1,false,!p.2,
   false,true,true,false,true,false,true,true,true,false, false,!p.1,false,p.2]

def packet (p : Pair) : Word :=
  [false,true,false,false,true,false] ++ Twist.zeros p.1 ++ Twist.zeros (!p.2) ++
    [false,true,false,true,false,true,false,false,true,false] ++
    Twist.zeros (!p.1) ++ Twist.zeros p.2

def finish : Word := false :: (List.replicate 16 true ++ false :: List.replicate 8 true)
def records (s : Data) := s.flatMap control
def sourceWord (s : Data) := records s ++ finish
def writes (s : Data) := s.flatMap packet
def finalWrite := produced (highs 0 finish)
def written (s : Data) := writes s ++ finalWrite

theorem parity {i j : Nat} (e : phase i=phase j) : i%2=j%2 := by
  unfold phase at e
  by_cases hi : i%2=1 <;> by_cases hj : j%2=1 <;> simp [hi,hj] at e <;> omega

theorem equivalent {i j : Nat} (e : phase i=phase j) (w : Word) :
    highs i w=highs j w := by
  induction w generalizing i j with
  | nil => rfl
  | cons b w ih =>
    rw [highs,highs,e,ih (show phase (i+1)=phase (j+1) by rw [later,later,e])]

theorem low {k : Nat} (e : k%2=0) (w : Word) : highs k w=highs 0 w :=
  equivalent (by rw [phase,e];rfl) _

theorem localWrite (p : Pair) :
    produced (highs 0 (control p))=packet p ∧ (packet p).length=18 ∧
      (packet p)[9]?=some (diff p) := by
  rcases p with ⟨_|_,_|_⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem lengths (s : Data) :
    (records s).length=24*s.length ∧ (writes s).length=18*s.length := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons p s ih =>
    rw [show records (p::s)=control p++records s by rfl,show writes (p::s)=packet p++writes s by rfl,
      List.length_append,List.length_append,show (control p).length=24 by rfl,
      (localWrite p).2.1,ih.1,ih.2,List.length_cons]
    omega

theorem size (s : Data) :
    (sourceWord s).length=24*s.length+26 ∧ (written s).length=18*s.length+36 := by
  rw [sourceWord,written,List.length_append,List.length_append,(lengths s).1,(lengths s).2]
  exact ⟨rfl,rfl⟩

theorem messages (s : Data) : produced (highs 0 (records s))=writes s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [show records (p::s)=control p++records s by rfl,concat,low (k:=0+(control p).length) (by rw [show (control p).length=24 by rfl]),
      show produced (highs 0 (control p) ++ highs 0 (records s))=
        produced (highs 0 (control p)) ++ produced (highs 0 (records s)) from List.flatMap_append,
      (localWrite p).1,ih]
    rfl

theorem sweepOne (s : Data) :
    tape (sourceWord s) (sourceWord s).length=written s := by
  have h := sweep (sourceWord s) 0
  change tape (sourceWord s) (0+(sourceWord s).length)=produced (highs 0 (records s++finish)) at h
  rw [Nat.zero_add,concat,low (k:=0+(records s).length) (by rw [(lengths s).1];omega),
    show produced (highs 0 (records s) ++ highs 0 finish)=
      produced (highs 0 (records s)) ++ finalWrite from List.flatMap_append,messages] at h
  exact h

theorem issued (s t : Data) :
    tape (sourceWord (s++t)) (24*s.length)=sourceWord t++writes s := by
  have e : sourceWord (s++t)=records s ++ sourceWord t := by
    simp [sourceWord,records]
  have h := block (sourceWord (s++t)) 0 (records s) (sourceWord t) e
  rwa [Nat.zero_add,(lengths s).1,messages] at h

theorem contact (s t : Data) (p : Pair) :
    let w := sourceWord (s++p::t)
    ∃ rest,tape w (w.length+18*s.length+9)=diff p :: rest := by
  let w := sourceWord (s++p::t)
  have e : written (s++p::t)=(writes s ++ (packet p).take 9) ++
      diff p :: ((packet p).drop 10 ++ written t) := by
    have g : packet p=(packet p).take 9 ++ diff p :: (packet p).drop 10 := by
      rcases p with ⟨_|_,_|_⟩ <;> rfl
    simp only [written,writes,List.flatMap_append,List.flatMap_cons]
    conv => lhs;rw [g]
    simp
  have f := block w w.length _ _ ((sweepOne _).trans e)
  rw [List.length_append,(lengths s).2,List.length_take,(localWrite p).2.1,
    show min 9 18=9 by decide,←Nat.add_assoc,List.cons_append] at f
  exact ⟨_,f⟩

end Rule30.Penta.Slant.Difference
