import Rule30.BobbinLogicReturnNormalCut

/-! Two distinct first phases suffice. If both resulting words have
bounded representatives under the phase action, so does the original.
This can apply even when each child is arbitrarily long. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
open Stack (Same)
open Stack.Countdown (Format Counts)
open Energy (mass)
open Branch (sec)
set_option Elab.async false

def Bounded (a : Tape) := ∃k,∀b,Same a b → mass b≤k

variable {p q i j : Digit} {a b u : Tape} {f : Format} {h : Nat}

theorem clear (c : Clear (sec a 0)) : Bounded a :=
  ⟨mass a,fun _ e => Nat.le_of_eq (bound c e)⟩

theorem lower (w : Tape) (d : p≠q) :
    w.length≤mass (move p w)+mass (move q w) := by
  have g : ∀i j r : Digit,i≠j → 1≤mass [i+r]+mass [j+r] := by decide
  induction w with
  | nil => exact Nat.zero_le _
  | cons r w ih =>
    change w.length+1≤mass ([p+r]++move p w)+mass ([q+r]++move q w)
    rw [Energy.mass.join,Energy.mass.join]
    have a := g p q r d
    omega

theorem split (d : p≠q) (x : Bounded (sec a p)) (y : Bounded (sec a q)) :
    Bounded a := by
  obtain ⟨l,c⟩ := x
  obtain ⟨r,e⟩ := y
  refine ⟨l+r,fun b w => ?_⟩
  have u := lower (sec b 0) d
  rw [←uniform,←uniform,Energy.mass.length] at u
  exact Nat.le_trans u (Nat.add_le_add (c (sec b p) (w.sectionAt [p]))
    (e (sec b q) (w.sectionAt [q])))

theorem noCount (p : 0<mass f.u) (n : Nat) (c : Bounded (f.word n)) :
    ¬Counts f h := by
  intro a
  obtain ⟨k,m⟩ := c
  obtain ⟨w,e,g⟩ := every a p n k
  exact Nat.not_le_of_gt g (m w e)

theorem excludes (n : Nat) (d : j≠i) :
    Excludes (List.replicate n i) j := by
  refine ⟨3-i,[],?_,?_⟩
  · change mass (move (3-i) (List.replicate n i))=0
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,move,List.map_cons,←move,mass,ih,
        show ∀r : Digit,3-r+r=3 by decide]
      rfl
  exact (show ∀i j : Digit,j≠i → 0<mass [3-i+j] by decide) _ _ d

theorem pure (n : Nat) (i : Digit) : Clear (List.replicate n i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨fun _ d => excludes (n+1) d,ih⟩

theorem plain (n : Nat) (e : sec a 0=List.replicate n i) : Bounded a :=
  clear (by rw [e];exact pure ..)

theorem pair (d : p≠q) (x : Clear (sec (sec a p) 0))
    (y : Clear (sec (sec a q) 0)) : Bounded a :=
  split d (clear x) (clear y)

theorem allCuts (c : Bounded a) (e : b++u=a) (q : Digit) (v : Tape)
    (p : 0<mass v) (h : Nat) : ¬Counts ⟨q,b,v,u⟩ h := by
  apply noCount p 0
  simpa [Format.word,Action.rep,e] using c

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
