import Rule30.TrackChimeFrostFlightTail

/-! For a nonempty appendant, select the required flight by counting
exact recurrences of the raw moving band ending just before the
tail. The moving band comparison is external and its width is unbounded. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def sameBand (x : Row) (s n m : Nat) :=
  ∀y : Int,15-↑s≤y → y≤15 → Ruler.frame x m y=Ruler.frame x n y

def nextCopy (x : Row) (s n m : Nat) :=
  n<m ∧ sameBand x s n m ∧ ∀u,n<u → u<m → ¬sameBand x s n u

inductive copies (x : Row) (s n : Nat) : Nat → Nat → Prop
  | here : copies x s n 0 n
  | later {k t u} : copies x s n k t → nextCopy x s t u → copies x s n (k+1) u

theorem repeatBand (w : Word) (r n d : Nat) :
    sameBand (seed w) (depth r) n (n+d) ↔ 2^r ∣ d := by
  have e := singleton.period (age w+n) d r
  rw [singleton.band,place] at e
  have a (k : Nat) : singleton.row k=Ruler.frame spark k := by
    rw [Clock.row,show singleton.P=1 from rfl,Nat.one_mul]
    rfl
  rw [sameBand,seed,←Ruler.add,←Ruler.add,←Nat.add_assoc,←a,←a,←e]
  change (∀y : Int,15-↑(depth r)≤y → y≤15 → _) ↔ (∀y : Int,y>14-↑(depth r) → y≤15 → _)
  exact forall_congr' (fun _ => imp_congr (by omega) Iff.rfl)

theorem firstCopy (w : Word) (r n : Nat) :
    nextCopy (seed w) (depth r) n (n+2^r) := by
  have a := Nat.two_pow_pos r
  refine ⟨by omega,(repeatBand _ _ _ _).mpr (Nat.dvd_refl _),fun u l h z => ?_⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  have m := Nat.le_of_dvd (show 0<v by omega) ((repeatBand _ _ _ _).mp z)
  omega

theorem nthCopy (w : Word) (r n k : Nat) :
    copies (seed w) (depth r) n k (n+k*2^r) := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact .here
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc];exact .later ih (firstCopy _ _ _)

theorem uniqueCopy {x : Row} {s n k t u : Nat} (h : copies x s n k t) (a : copies x s n k u) :
    t=u := by
  induction h generalizing u with
  | here => cases a;rfl
  | later g q ih =>
    cases a with
    | later h p =>
      have y := ih h
      subst_vars
      obtain ⟨b,c,f⟩ := p
      obtain ⟨d,e,z⟩ := q
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun l => z _ b l c)
      exact Nat.le_of_not_gt (fun l => f _ d l e)

variable (p : CTS.Program) (w : Word)

theorem repeatsAt (i k : Nat) :
    copies (seed w) (tail p w i) (tick p w i 0) k (tick p w i k) := by
  have a := restoredAge p w i 0
  have b := restoredAge p w i k
  rw [due,Nat.zero_mul] at a
  rw [due,period] at b
  rw [tail,show tick p w i k=tick p w i 0+k*2^(height p w i) by omega]
  exact nthCopy _ _ _ _

def linked (x : Row) (s t n k m : Nat) :=
  ∃u,copies x t n k u ∧ firstPass x u s m

theorem linkedAt (i : Nat) (g : line p w i≠[]) :
    linked (seed w) (site p w i) (tail p w i) (tick p w i 0)
      (Snap.pack (send p w i)) (tick p w (i+1) 0) :=
  ⟨_,repeatsAt p w _ _,(regenerate p w i g).1⟩

theorem uniqueLink {x : Row} {s t n k u v : Nat}
    (a : linked x s t n k u) (b : linked x s t n k v) : u=v := by
  obtain ⟨m,e,c⟩ := a
  obtain ⟨l,f,d⟩ := b
  have y := uniqueCopy e f
  subst l
  obtain ⟨_,h,j,z⟩ := c
  obtain ⟨_,p,q,r⟩ := d
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun g => z _ p g ((sweep _ _ _).mp q).1))
    (Nat.le_of_not_gt (fun g => r _ h g ((sweep _ _ _).mp j).1))

end Rule30.TrackChime.Frost.Flight
