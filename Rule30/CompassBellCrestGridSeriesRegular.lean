import Rule30.CompassBellCrestGridSeriesUnique

/-!
No finite automaton labels the literal tapes, even if required
to work only beyond an arbitrary number of stages. All enabled
stages in the distinguishing banks form a common suffix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
open Pulse (Word)
open Ring.Peak

def thresholdWord (h n : Nat) := copies D n++(copies N (2^h-n)++copies V n)
def Match {S : Type} (step : S → Bool → S) (u v : Word) :=
  ∀ s,u.foldl step s=v.foldl step s

variable {S : Type} {step : S → Bool → S} {u v w z : Word} {h n p : Nat}

theorem Match.append (a : Match step u v) (b : Match step w z) :
    Match step (u++w) (v++z) := by
  intro s;rw [List.foldl_append,List.foldl_append,a,b]

theorem Match.repeated (e : Match step u v) (k : Nat) :
    Match step (copies u k) (copies v k) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => exact e.append ih

theorem Match.tile (e : Match step (thresholdWord h n) (thresholdWord h p))
    (a : n≤top h) (b : p≤top h) (i : Nat) (x : Bool) :
    Match step (Grid.Series.tile (stage h n i x) h 0) (Grid.Series.tile (stage h p i x) h 0) := by
  intro s
  unfold Match thresholdWord at e
  simp only [List.foldl_append] at e
  simp only [Series.tile,walk,expand,tape,unroll,stage,Nat.min_eq_left a,Nat.min_eq_left b,
    List.foldl_append]
  rw [e]

theorem Match.line (e : Match step (thresholdWord h n) (thresholdWord h p))
    (a : n≤top h) (b : p≤top h) (i : Nat) (w : Word) :
    Match step (Series.line (series h n i w) h 0) (Series.line (series h p i w) h 0) := by
  induction w generalizing i with
  | nil => exact ((e.tile a b _ true).repeated 43).append (fun _ => rfl)
  | cons x w ih => exact ((e.tile a b i x).repeated 43).append (ih _)

def setting (h i n : Nat) (l : n≤top h) : Bank :=
  ⟨h,n,(suffix h i).mask,l,(suffix h i).shape⟩

theorem boundSetting (h i n : Nat) (l : n≤top h) :
    (setting h i n l).index=min i (top h) := suffixIndex _ _

theorem nonregular (d : Nat) {L : Word → Prop}
    (labels : ∀ a : Bank,d≤a.index → (L a.seed ↔ accepts a.seed)) :
    ¬Color.regular L := by
  rintro ⟨T,⟨count⟩,init,move,flag,ok⟩
  obtain ⟨c⟩ := tableCount count init
  let k := c.size+d
  let f (m : Nat) (s : T) := (thresholdWord k (d+m)).foldl move s
  have small (m : Nat) (g : m<c.size+1) : d+m≤top k := by
    have t : k<2^k := Nat.lt_two_pow_self
    unfold top;unfold k at *;omega
  have distinguish (m n : Nat) (x : m<c.size+1) (y : n<c.size+1) (l : m<n)
      (e : f m=f n) : False := by
    let a := setting k (d+m) (d+m) (small m x)
    let b := setting k (d+m) (d+n) (small n y)
    have g : a.index=d+m := (boundSetting ..).trans (Nat.min_eq_left (small m x))
    have j : b.index=d+m := (boundSetting ..).trans (Nat.min_eq_left (small m x))
    have q : Match move (thresholdWord k (d+m)) (thresholdWord k (d+n)) := congrFun e
    have w : a.seed.foldl move init=b.seed.foldl move init :=
      q.line (small m x) (small n y) 0 (suffix k (d+m)).mask init
    have z : b.hit := by rw [Bank.hit,j];change d+m<d+n;omega
    have r := ((ok _).trans ((labels b (by omega)).trans b.verdict)).mpr z
    rw [←w] at r
    have u := ((ok _).trans ((labels a (by omega)).trans a.verdict)).mp r
    rw [Bank.hit,g] at u
    exact Nat.lt_irrefl _ u
  suffices c.size+1≤c.size by omega
  apply Triad.numbers (fun i => c.index (f i)) _ _ (fun _ _ => c.below _)
  intro i j x y e
  have r := c.distinct _ _ e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (distinguish _ _ x y l r)
  · exact l
  exact False.elim (distinguish _ _ y x l r.symm)

theorem sourceNonregular : ¬Color.regular accepts := nonregular 0 (fun _ _ => Iff.rfl)

theorem physicalNonregular :
    ¬Color.regular (fun w => Watched.alarm.eventually
      (Queue.Tower.Sentry.Canal.Compare.Series.code.row w)) :=
  nonregular 0 (fun a _ => Queue.Tower.Sentry.Canal.Compare.Series.everyTick a)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
