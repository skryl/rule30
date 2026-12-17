import Rule30.BobbinStationFoldProgram
import Rule30.BobbinStationFoldBefore

/-!
An input word travels to the fixed observer. The finite local program
runs once per crossing, including the crossings before and after the
one seen by the observer. Only Rule 30 acts after initialization.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold
open Flight (Blank span site)
open Home (Local)
open Array (depth store read moment times)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def input (m n : Nat) (s : List Bool) (p q : Bool) :=
  Flight.launch (row s p q) 62 (span m n)
def copy (m n k : Nat) (s : List Bool) (p q : Bool) (t : Nat) : Row :=
  fun i => run (input m n s p q) (span m k+t) (site m n k i)

variable (m n k : Nat) (s : List Bool) (p q : Bool)

theorem installed :
    HiddenTile.Restart.Past (input m n s p q)
      (-4*↑((code s).length*272+272)-4*↑(span m n)) ∧
    Blank (input m n s p q) (62-↑(span m n)) :=
  ⟨Flight.quiet (background (entry s p q)) (by omega) _,Flight.clear _ _ _⟩

theorem seen (bound : Array.depth s≤m) (t : Nat) (i : Int)
    (lo : -272-↑(store s)+↑t≤i) :
    copy m n k s p q t i=run (row s p q) t i := by
  unfold Array.depth at bound
  exact Flight.replay (blank s p q) _ _ _ _ _ (by omega)

/-- The complete leading cone is the translated initial program. -/
theorem direct (bound : Array.depth s≤m) (i : Int) (lo : -272-↑(store s)≤i) :
    input m n s p q (i-↑(span m n))=row s p q i := by
  have h := seen m n 0 s p q bound 0 i (by omega)
  simpa [copy,site,span,run] using h

private theorem sameAlarm {x y : Row} (h : ∀ i, -33≤i → i≤6 → x i=y i) :
    (watch .invert false).fires x ↔ (watch .invert false).fires y := by
  rw [triggered,triggered]
  constructor
  · intro f i hi
    rw [←h _ (by omega) (by omega)]
    exact f _ hi
  intro f i hi
  rw [h _ (by omega) (by omega)]
  exact f _ hi

theorem approach (bound : Array.depth s≤m) (t : Nat) (le : t<span m n) :
    ¬detector.fires (run (input m n s p q) t) := by
  have a : Local (input m n s p q) (Home.startRow m n p q) (-33-↑(span m n)) 0 := by
    intro i lo
    rw [Int.add_zero,show i=i+↑(span m n)-↑(span m n) by omega,
      direct m n s p q bound _ (by omega),edge _ _ _ _ (by omega)]
    have z := Flight.replay (Home.blank p q) m n 0 0 (i+↑(span m n))
      (by unfold Array.depth at bound;omega)
    simpa [Home.startRow,site,span,run] using z.symm
  have e : (watch .invert false).fires (run (input m n s p q) t) ↔
      (watch .invert false).fires (run (Home.startRow m n p q) t) := by
    apply sameAlarm
    intro i lo _
    simpa only [Int.add_zero] using a.next t i (by omega)
  intro z
  have f := e.mp (implies z)
  exact early (Flight.clear _ _ _) (Flight.arrival (Home.blank p q) (span m n)) t le f

theorem stationary (bound : Array.depth s≤m) (t : Nat) :
    detector.fires (run (input m n s p q) t) ↔
      span m n≤t ∧ hit s p q (t-span m n) := by
  by_cases lt : t<span m n
  · exact iff_of_false (approach m n s p q bound t lt) (by omega)
  rw [and_iff_right (by omega : span m n≤t)]
  have e := ordinary s p q (t-span m n)
  rw [←Flight.arrival (blank s p q) (span m n),←run_add,Nat.add_sub_of_le (by omega)] at e
  exact e

theorem cone {x : Row} (bound : Array.depth s≤m)
    (h : ∀ i : Int, -272-↑(store s)-↑(span m n)≤i → x i=input m n s p q i)
    (t : Nat) (le : t≤span m n+store s) :
    detector.fires (run x t) ↔ span m n≤t ∧ hit s p q (t-span m n) := by
  have z : Local x (input m n s p q) (-272-↑(store s)-↑(span m n)) 0 := by
    intro i hi
    rw [Int.add_zero,h _ hi]
  rw [←stationary m n s p q bound t]
  apply identical
  intro i lo _
  simpa only [Int.add_zero] using z.next t i (by omega)

theorem atIndex {i : Nat} (hi : i<s.length) :
    Input (run (row s p q) (read i)) (Stream.wire (cell false s[i])
      (program (deck (s.drop (i+1))))) (state (p && q) (s.take i)) := by
  have h := selected (s.drop (i+1)) p q (s.take i) s[i]
  have e : s.take i++s[i]::s.drop (i+1)=s := by
    rw [←List.singleton_append,←List.append_assoc,←List.concat_eq_append,
      List.take_concat_get hi,List.take_append_drop]
  rw [e,List.length_take,Nat.min_eq_left (by omega)] at h
  exact h

theorem record (bound : Array.depth s≤m) {i : Nat} (hi : i<s.length) :
    let f := copy m n k s p q
    let b := state (p && q) (s.take i) || s[i]
    f (read i) (-272)=(!s[i]) ∧ f (read i+272) 0=s[i] ∧
    f (read i+824) 1=b ∧ f (read i+1088) 6=(!b) ∧ f (read i+1096) 1=b := by
  obtain ⟨a,b,c,d,e⟩ := observed (atIndex s p q hi)
  rw [←run_add] at b c d e
  have l := times s hi
  have g := seen m n k s p q bound
  exact ⟨(g _ _ (by omega)).trans a,(g _ _ (by omega)).trans b,
    (g _ _ (by omega)).trans c,(g _ _ (by omega)).trans d,(g _ _ (by omega)).trans e⟩

theorem extend (b : Bool) (s : List Bool) (d : Bool) :
    state b (s++[d])=(state b s || d) := by
  cases b <;> cases d <;> simp [state]

theorem endSignal :
    run (row s p q) (store s-264) 1=state (p && q) s := by
  by_cases er : s=[]
  · subst s
    have a := (path (first [] p q)).2.2.2.2.1
    rw [←run_add] at a
    simpa [answer,Pair.nand,store,Array.read,moment,state] using a
  have pos : 0<s.length := by cases s <;> simp_all
  have re : ∃ u d, s=u++[d] := by
    have h := List.take_concat_get (show s.length-1<s.length by omega)
    rw [show s.length-1+1=s.length by omega,List.take_length,List.concat_eq_append] at h
    exact ⟨_,_,h.symm⟩
  obtain ⟨s,d,rfl⟩ := re
  · have a := (observed (selected [] p q s d)).2.2.2.2
    rw [←run_add] at a
    rw [extend,show store (s++[d])-264=read s.length+1096 by
      simp [store,Array.read,moment];omega]
    exact a

theorem finalSignal (bound : Array.depth s≤m) :
    copy m n k s p q (store s-264) 1=state (p && q) s :=
  (seen m n k s p q bound _ _ (by omega)).trans (endSignal s p q)

end Rule30.Quad.Command.BobbinStation.Bank.Fold
