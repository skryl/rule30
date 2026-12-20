import Rule30.HiddenFollowPhaseScriptSlot

/-!
The program replaces a finite part of the original periodic
register. Each opcode advances the initial clock by 26 phases
modulo 34. All programs of all lengths use precisely the same
two exterior backgrounds, even at the same absolute coordinates.
-/
namespace Rule30.HiddenFollow.Phase.Script
open HiddenTile
open Tap (Supply)
open Loop.Refire (East)

def tape : List Op → List Symbol
  | [] => []
  | a::u => slot a++one::tape u

def patch (x : Row) (j : Int) (p : Nat) : List Symbol → Row
  | [] => x
  | a::v => fun i =>
    let m := j-↑a.width
    if i<m then patch x m (p+a.shift) v i
    else if i<j then (a.word p).testBit (i-m).toNat else x i

def load (a b c : Bool) (u : List Op) :=
  patch (Tap.load a b c) (-2931) 16 (tape u)

variable {x y : Row} {j : Int} {p : Nat} {v : List Symbol}

theorem Deck.congr (h : Deck x j p v) (e : ∀ i<j, x i=y i) : Deck y j p v := by
  induction v generalizing j p with
  | nil => exact fun n => (h n).congr e
  | cons a v ih =>
    rw [Deck] at h ⊢
    refine ⟨fun k l => ?_,ih h.2 (fun i l => e i (by omega))⟩
    rw [←e _ (by omega)]
    exact h.1 k l

theorem installed (r : Supply x (j-↑(width v)) (p+shift v)) :
    Deck (patch x j p v) j p v := by
  induction v generalizing j p with
  | nil =>
    rw [width,shift,Int.natCast_zero,Int.sub_zero,Nat.add_zero] at r
    exact r
  | cons a v ih =>
    rw [Deck]
    constructor
    · intro k l
      simp only [patch,if_neg (show ¬j-↑a.width+↑k<j-↑a.width by omega),
        if_pos (show j-↑a.width+↑k<j by omega),
        show (j-↑a.width+↑k-(j-↑a.width)).toNat=k by omega]
    rw [width,shift,show j-↑(a.width+width v)=j-↑a.width-↑(width v) by omega,
      ←Nat.add_assoc] at r
    apply (ih r).congr
    intro i l
    simp only [patch,if_pos l]

theorem untouched (x : Row) (j : Int) (p : Nat) (v : List Symbol) (i : Int)
    (l : i<j-↑(width v) ∨ j≤i) : patch x j p v i=x i := by
  induction v generalizing j p with
  | nil => rfl
  | cons a v ih =>
    rw [width] at l
    rw [patch]
    dsimp only
    split
    · exact ih _ _ (by omega)
    split
    · omega
    rfl

theorem sum (u v : List Symbol) :
    width (u++v)=width u+width v ∧ shift (u++v)=shift u+shift v := by
  induction u with
  | nil => simp [width,shift]
  | cons a u ih => simp [width,shift,ih.1,ih.2,Nat.add_assoc]

theorem shape (u : List Op) :
    width (tape u)=124176*u.length ∧ shift (tape u)%34=26*u.length%34 := by
  induction u with
  | nil => decide
  | cons a u ih =>
    have l := balanced a false
    have w : one.width=1194 := rfl
    have s : one.shift=13 := rfl
    rw [tape,(sum _ _).1,(sum _ _).2,width,shift,w,s,List.length_cons]
    omega

theorem drop (h : Supply x j p) (n : Nat) :
    Supply x (j-1194*↑n) (p+13*n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have w := ih.tail
    rwa [show span true=1194 by rfl,
      show j-1194*(n:Int)-↑(1194:Nat)=j-1194*↑(n+1:Nat) by omega,
      show p+13*n+13=p+13*(n+1) by omega] at w

theorem loaded (a b c : Bool) (u : List Op) :
    East (load a b c u) (-1737) (Bridge.word a b c) ∧
    Deck (load a b c u) (-1737) 3 (one::tape u) := by
  obtain ⟨h,z⟩ := Tap.loaded a b c
  have r : Supply (Tap.load a b c) (-2931) 16 := z.tail
  obtain ⟨w,l⟩ := shape u
  constructor
  · intro i
    rw [load,untouched _ _ _ _ _ (.inr (by omega))]
    exact h i
  rw [Deck]
  constructor
  · intro i g
    rw [load,untouched _ _ _ _ _ (.inr (by have : one.width=1194 := rfl;omega))]
    exact z.head i g
  apply installed
  have e := drop r (104*u.length)
  rw [show (-2931:Int)-↑(width (tape u))= -2931-1194*↑(104*u.length:Nat) by omega]
  intro n
  exact (e n).rephase (by omega)

theorem exterior (a b c : Bool) (u : List Op) (i : Int)
    (l : i< -2931-124176*↑u.length ∨ -2931≤i) :
    load a b c u i=Tap.load a b c i := by
  have w := (shape u).1
  exact untouched _ _ _ _ _ (by omega)

end Rule30.HiddenFollow.Phase.Script
