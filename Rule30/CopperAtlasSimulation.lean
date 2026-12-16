import Rule30.CopperAtlasEncode

/-! A simulation with the guarded 0110 as the source event. A quiet payload that later empties keeps the empty configuration and the detector stays silent. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
variable (p : Program) (w : Word)
open Watched (alarm)

def detected {r : Program} (s : Config r) := Flag.carries s.tape

def Rel (s : Config (program p)) (x : Row) :=
  (∃w a b i, live (program p) (input p w a b) i ∧
    (active a b → i≤birth p w a) ∧ s=current p w a b i ∧
    x=run (seed p w a b) (time p w a b i)) ∨
  (halted s ∧ ∀t, ¬alarm.fires (run x t))

variable (a b : Bool)
theorem firing (h : active a b) :
    alarm.fires (run (seed p w a b) (date p w a b)) ∧
    ∀ t<date p w a b, ¬alarm.fires (run (seed p w a b) t) := by
  simp only [atZero]
  exact ((layout p w a b).reported a b h).1

theorem quiet (t : Nat) : ¬alarm.fires (run (seed p w true true) t) := by
  rw [atZero];exact (layout p w true true).silent.1 t

theorem beforeStop : birth p w a<stop p w a b := by
  unfold birth stop enter finish send index
  split <;> omega

theorem onTime (i : Nat) (l : i≤birth p w a) (h : active a b) :
    time p w a b i<date p w a b :=
  Nat.lt_trans (rising p w a b _ _ (Nat.lt_of_le_of_lt l (beforeStop p w a b))
    (low p w a b)) (timely p w a b h)

theorem dead {r : Program} {s : Config r} (h : halted s) :
    CTS.next s=s ∧ ¬detected s := by
  refine ⟨Siren.freeze h 1,?_⟩
  rw [detected,show s.tape=[] from h]
  exact Flag.clean (by decide)

def simulation : Simulation (@CTS.next (program p)) detected alarm where
  Rel := Rel p
  finish := by
    rintro _ _ (⟨w,a,b,i,h,g,rfl,rfl⟩|⟨z,_⟩) m
    · have e := (marker p w a b).mp ⟨i,m⟩
      have u := onTime p w a b i (g e) e
      refine ⟨date p w a b-time p w a b i,?_⟩
      rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
      exact (firing p w a b e).1
    exact False.elim ((dead z).2 m)
  advance := by
    rintro _ _ (⟨w,a,b,i,h,g,rfl,rfl⟩|⟨z,silence⟩) m
    · have v (e : active a b) : i+1≤birth p w a := by
        have u := g e
        by_cases r : i=birth p w a
        · subst i;exact False.elim (m (onset p w a b e).1)
        omega
      by_cases z : halted (current p w a b i)
      · have f : ¬active a b := fun e => low p w a b i
          (Nat.lt_of_le_of_lt (g e) (beforeStop p w a b)) z
        obtain ⟨rfl,rfl⟩ := negative f
        rw [(dead z).1]
        refine ⟨1,by decide,.inr ⟨z,?_⟩,?_⟩
        · intro t;rw [←run_add,←run_add];exact quiet p w _
        intro j _;rw [←run_add];exact quiet p w _
      have y : live (program p) (input p w a b) (i+1) := by
        intro j l
        rcases Nat.eq_or_lt_of_le (show j≤i by omega) with rfl|f
        · exact z
        exact h _ f
      have u := rising p w a b i (i+1) (by omega) y
      refine ⟨time p w a b (i+1)-time p w a b i,by omega,
        .inl ⟨w,a,b,i+1,y,v,?_,?_⟩,?_⟩
      · rw [current,successor]
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
      intro j l r
      rw [←run_add] at r
      by_cases e : active a b
      · have n := onTime p w a b (i+1) (v e) e
        exact (firing p w a b e).2 _ (by omega) r
      obtain ⟨rfl,rfl⟩ := negative e
      exact quiet p w _ r
    rw [(dead z).1]
    refine ⟨1,by decide,.inr ⟨z,?_⟩,fun j _ => silence j⟩
    intro t;rw [←run_add];exact silence _

theorem begins :
    (simulation p).Rel (start p w a b) ((encoding p).row (a::b::w)) :=
  .inl ⟨w,a,b,0,by intro i l;omega,fun _ => Nat.zero_le _,rfl,by rw [timeZero,installed];rfl⟩

end Rule30.Copper.Atlas
