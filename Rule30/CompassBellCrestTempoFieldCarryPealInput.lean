import Rule30.CompassBellCrestTempoFieldCarryPealFirst

/-! A literal three-letter code per input bit. The first two
letters are fixed, and the third is the input bit itself.
A single leading zero block leaves one complete baseline cycle. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
open Pulse (Word)
open Recur


def triple (b : Bool) : Word := [true,false,b]
def deck (w : Word) := (false::w).flatMap triple
def seed (w : Word) := Chime.seed (deck w)
def quiet := Chime.seed []
def atTurn (n : Nat) := 3*n+5
def Start (w : Word) (n : Nat) := w[n]?=some true ∧ ∀j<n,w[j]?≠some true

variable {w : Word} {i n : Nat}

theorem width (w : Word) : (w.flatMap triple).length=3*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      show (triple b).length=3 by rfl]
    omega

theorem size (w : Word) : (deck w).length=3*w.length+3 := by
  rw [deck,width,List.length_cons];omega

theorem ticked (i : Nat) : Chime.menu [] i=Chime.tick i := by
  rw [Chime.tailMenu _ _ (by simp),List.length_nil,Nat.sub_zero]

theorem control (w : Word) (i : Nat) :
    Chime.menu (w.flatMap triple) i=
      (if i%3=2 then w[i/3]?.getD false else Chime.tick i) := by
  induction w generalizing i with
  | nil =>
    rw [List.flatMap_nil,ticked]
    split
    · rename_i h
      simp [Chime.tick,h]
    rfl
  | cons b w ih =>
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ ∃j,i=j+3 by { by_cases g : i<3 <;> first | omega | exact Or.inr (Or.inr (Or.inr ⟨i-3,by omega⟩)) } with rfl|rfl|rfl|⟨j,rfl⟩
    · rfl
    · rfl
    · rfl
    rw [List.flatMap_cons,Chime.menu,List.length_append,
      show (triple b).length=3 by rfl,show j+3=3+j by omega,
      show (3+j)-(3+(w.flatMap triple).length)=j-(w.flatMap triple).length by omega,
      show (triple b++w.flatMap triple).drop (3+j)=(w.flatMap triple).drop j by
        rw [←List.drop_drop,show (3:Nat)=(triple b).length by rfl,List.drop_left],
      show (3+j)/3=j/3+1 by omega,List.getElem?_cons_succ,
      show (3+j)%3=j%3 by omega,show Chime.tick (3+j)=Chime.tick j by
        unfold Chime.tick;rw [show (3+j)%3=j%3 by omega]]
    exact ih j

theorem bit (w : Word) (i : Nat) : Chime.menu (deck w) (atTurn i)=w[i]?.getD false := by
  rw [deck,control,if_pos (by unfold atTurn;omega),
    show atTurn i/3=i+1 by unfold atTurn;omega,List.getElem?_cons_succ]

theorem locate (h : Chime.menu (deck w) i≠Chime.menu [] i) :
    ∃j,i=atTurn j ∧ w[j]?=some true := by
  rw [deck,control,ticked] at h
  split at h
  · rename_i p
    rw [Chime.tick,p] at h
    cases e : i/3 with
    | zero => rw [e] at h;exact False.elim (h rfl)
    | succ j =>
      rw [e,List.getElem?_cons_succ] at h
      exact ⟨j,by unfold atTurn;omega,by cases q : w[j]? with
        | none => rw [q] at h;exact False.elim (h rfl)
        | some b => cases b with
          | false => rw [q] at h;exact False.elim (h rfl)
          | true => rfl⟩
  contradiction

theorem Start.bound (g : Start w n) : n<w.length :=
  Nat.lt_of_not_ge fun h => by
    have r := g.1
    rw [List.getElem?_eq_none h] at r
    contradiction

theorem Start.before (g : Start w n) (i : Nat) (h : i<atTurn n) :
    Chime.menu (deck w) i=Chime.menu [] i := by
  apply Classical.byContradiction
  intro p
  obtain ⟨j,rfl,q⟩ := locate p
  exact g.2 j (by unfold atTurn at h;omega) q

theorem Start.changed (g : Start w n) :
    Chime.menu (deck w) (atTurn n)≠Chime.menu [] (atTurn n) := by
  rw [bit,g.1,ticked,Chime.tick,show atTurn n%3=2 by unfold atTurn;omega]
  decide

theorem constant (h : ¬∃n,Start w n) : seed w=quiet := by
  have e : Chime.menu (deck w)=Chime.menu [] := by
    funext i
    apply Classical.byContradiction
    intro f
    obtain ⟨k,_,p⟩ := locate f
    have m : ∀n : Nat,∀j<n,w[j]?≠some true := by
      intro n
      induction n with
      | zero => intro j l;omega
      | succ n ih =>
        intro j l q
        by_cases s : j<n
        · exact ih j s q
        rw [show j=n by omega] at q
        exact h ⟨n,q,ih⟩
    exact m (k+1) k (by omega) p
  rw [seed,quiet,Chime.seed,Chime.seed,e]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
