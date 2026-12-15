import Rule30.CompassGrowthCounterRaceDualMachine

/-!
One positive lag per ordinary machine instruction, with every
intervening tick silent. The upper zero can start arbitrarily many
additional X instructions before either halt or the growth loop.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Stop (detector)
open Select (spin)
open Beacon (Task small large)

def beginAt : Nat → Nat
  | 0 => 0
  | i+1 => change i

theorem lead (i : Nat) : beginAt i<due i := by
  cases i with
  | zero => decide
  | succ i =>
    have h := room i
    rw [beginAt,due,next,change];omega

inductive Rel : State → Row → Prop where
  | first (x y : Nat) (b : Bool) (i : Nat) (a : i≤x) (g : i≤y) :
      Rel (start i (x-i) (y-i) (spin b i)) (run (board x y b) (beginAt i))
  | second (x y : Nat) (b : Bool) (i : Nat) (a : i≤x) (g : i<y) :
      Rel (other i (x-i) (y-i-1) (spin b (i+1))) (run (board x y b) (due i))
  | drainAt (x y : Nat) (b : Bool) (i t : Nat) (a : i≤x) (g : y≤i)
      (h : spin b y=true) (l : t≤xTime i) :
      Rel (drain i (x-i)) (run (board x y b) t)
  | early (x y : Nat) (b : Bool) (l : y≤x) (h : spin b y=false) :
      Rel (stop (x-y) 0) (run (board x y b) (due y))
  | delayed (x y : Nat) (b : Bool) (k : Nat) (h : Continues x y b) (e : out (phase x)=false) :
      Rel (stop 0 k) (run (board x y b) (change x))
  | refund (x y : Nat) (b : Bool) (l : x<y) (f : out (phase x)=true) :
      Rel (pay (y-x-1) true) (run (board x y b) (change x))
  | bonusAt (x y : Nat) (b : Bool) (l : y≤x) (h : spin b y=true) (f : out (phase x)=true) :
      Rel (bonus true) (run (board x y b) (change x))
  | growth (s : Task) (z : Row) (h : Beacon.VisitAt 0 s z) : Rel (late s) z

theorem into {x y : Nat} {b : Bool} (h : Continues x y b) (e : out (phase x)=true) (s : Task) :
    Beacon.VisitAt 0 s (run (board x y b) (change x+Beacon.phase s.fast)) :=
  ⟨_,_,armed h e,by unfold Beacon.phase;split <;> decide,run_add _ _ _⟩

def simulation : Two.Realizes program detector where
  Rel := Rel
  finish := by
    intro c z r liveState
    cases r with
    | growth s z h => exact False.elim (live s liveState)
    | early x y b l h => exact ⟨0,(wins l h).1⟩
    | delayed x y b k h e => exact ⟨26,by rw [←run_add];exact (later h e).1⟩
    | _ => cases liveState
  advance := by
    intro c z r liveState
    cases r with
    | growth s z h =>
      rw [late_step]
      exact ⟨Beacon.lag 0 s,Beacon.progress 0 s,.growth _ _ h.next,fun t _ q => h.quiet ⟨t,q⟩⟩
    | early | delayed => exact False.elim (liveState rfl)
    | first x y b i a g =>
      obtain ⟨h,k⟩ := chooseY a g b
      rw [←h,k]
      have u := lead i
      refine ⟨due i-beginAt i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
        by_cases e : i=y
        · subst i
          rw [if_pos rfl]
          cases p : spin b y
          · exact .early _ _ _ a p
          exact .drainAt _ _ _ _ _ a (Nat.le_refl _) p (by unfold due xTime;omega)
        rw [if_neg e]
        exact .second _ _ _ _ a (by omega)
      intro t ht
      rw [←run_add]
      have d := order g
      have v := order a
      unfold due at u ht
      exact safe (by unfold due;omega) (by unfold change;omega)
    | second x y b i a g =>
      obtain ⟨h,k⟩ := chooseX a g b
      rw [←h,k]
      refine ⟨29,by decide,?_,?_⟩
      · rw [←run_add,show due i+29=change i by rfl]
        by_cases e : i=x
        · subst i
          rw [if_pos rfl]
          cases p : out (phase x)
          · exact .delayed _ _ _ _ (.inl g) p
          exact .refund _ _ _ g p
        rw [if_neg e]
        exact .first _ _ _ (i+1) (by omega) g
      intro t ht
      rw [←run_add]
      have d := twice g
      have v := order a
      have w := room i
      exact safe (by unfold due;omega) (by unfold due change;omega)
    | drainAt x y b i t a g h l =>
      obtain ⟨q,k⟩ := chooseD a h
      rw [←q,k]
      have u : t<change i := by unfold xTime at l;unfold change;omega
      refine ⟨change i-t,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
        by_cases e : i=x
        · subst i
          rw [if_pos rfl]
          cases p : out (phase x)
          · exact .delayed _ _ _ _ (.inr h) p
          exact .bonusAt _ _ _ g h p
        rw [if_neg e]
        have w := room i
        exact .drainAt _ _ _ _ _ (by omega) (by omega) h (by rw [xTime,next,change];omega)
      intro d hd
      rw [←run_add]
      have v := order a
      unfold change at u hd
      exact quiet (.inr h) (by unfold change;omega)
    | refund x y b l f =>
      rw [endX l]
      have a : Continues x y b := .inl l
      refine ⟨9,by decide,?_,fun t _ e => (armed a f).quiet ⟨t,e⟩⟩
      rw [←run_add]
      exact .growth _ _ (into a f (large (y-x)))
    | bonusAt x y b _ h f =>
      rw [endD]
      have a : Continues x y b := .inr h
      refine ⟨5,by decide,?_,fun t _ e => (armed a f).quiet ⟨t,e⟩⟩
      rw [←run_add]
      exact .growth _ _ (into a f (small 1))

theorem starts (x y : Nat) (b : Bool) : simulation.Rel (initial x y b) (board x y b) :=
  Rel.first _ _ _ 0 (Nat.zero_le _) (Nat.zero_le _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
