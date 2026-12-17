import Rule30.BobbinStationArrayProgram

/-!
An input word travels to the fixed observer. The finite local program
runs once per crossing, including the crossings before and after the
one seen by the observer. Only Rule 30 acts after initialization.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array
open Flight (Blank span site)
open Home (Local)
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

theorem seen (bound : depth s≤m) (t : Nat) (i : Int)
    (lo : -272-↑(store s)+↑t≤i) :
    copy m n k s p q t i=run (row s p q) t i := by
  unfold depth at bound
  exact Flight.replay (blank s p q) _ _ _ _ _ (by omega)

/-- The complete leading cone is the translated initial program. -/
theorem direct (bound : depth s≤m) (i : Int) (lo : -272-↑(store s)≤i) :
    input m n s p q (i-↑(span m n))=row s p q i := by
  have h := seen m n 0 s p q bound 0 i (by omega)
  simpa [copy,site,span,run] using h

theorem approach (bound : depth s≤m) (t : Nat) (le : t<span m n) :
    ¬detector.fires (run (input m n s p q) t) := by
  have a : Local (input m n s p q) (Home.startRow m n p q) (-33-↑(span m n)) 0 := by
    intro i lo
    rw [Int.add_zero,show i=i+↑(span m n)-↑(span m n) by omega,
      direct m n s p q bound _ (by omega),edge _ _ _ _ (by omega)]
    have z := Flight.replay (Home.blank p q) m n 0 0 (i+↑(span m n))
      (by unfold depth at bound;omega)
    simpa [Home.startRow,site,span,run] using z.symm
  have e : Pair.detector.fires (run (input m n s p q) t) ↔
      Pair.detector.fires (run (Home.startRow m n p q) t) := by
    apply Home.sameAlarm
    intro i lo _
    simpa only [Int.add_zero] using a.next t i (by omega)
  intro z
  have f := e.mp (implies z)
  rw [Home.approaching] at f
  omega

theorem stationary (bound : depth s≤m) (t : Nat) :
    detector.fires (run (input m n s p q) t) ↔
      span m n≤t ∧ hit s p q (t-span m n) := by
  by_cases lt : t<span m n
  · exact iff_of_false (approach m n s p q bound t lt) (by omega)
  rw [and_iff_right (by omega : span m n≤t)]
  have e := ordinary s p q (t-span m n)
  rw [←Flight.arrival (blank s p q) (span m n),←run_add,Nat.add_sub_of_le (by omega)] at e
  exact e

theorem cone {x : Row} (bound : depth s≤m)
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

theorem times {i : Nat} (hi : i<s.length) :
    read i+1360≤store s := by unfold store read moment;omega

theorem atIndex {i : Nat} (hi : i<s.length) :
    Input (run (row s p q) (read i)) (Stream.wire (cell s[i])
      (program (deck (s.drop (i+1))))) false := by
  have h := selected (s.drop (i+1)) p q (s.take i) s[i]
  have e : s.take i++s[i]::s.drop (i+1)=s := by
    rw [←List.singleton_append,←List.append_assoc,←List.concat_eq_append,
      List.take_concat_get hi,List.take_append_drop]
  rw [e,List.length_take,Nat.min_eq_left (by omega)] at h
  exact h

theorem observed (bound : depth s≤m) {i : Nat} (hi : i<s.length) :
    let f := copy m n k s p q
    f (read i) (-272)=(!s[i]) ∧
    (∀ j : Int, -271≤j → j≤6 → f (read i) j=wanted j) ∧
    f (read i+280) 1=(!s[i]) ∧ f (read i+552) 1=s[i] ∧
    f (read i+816) 6=(!s[i]) ∧
    f (read i+824) 1=(!(s[i] && f (read i+816) 7)) := by
  have w := atIndex s p q hi
  obtain ⟨a,b,c,d,e,_⟩ := data w
  rw [←run_add] at b c d
  rw [←run_add,←run_add] at e
  have l := times s hi
  have g := seen m n k s p q bound
  refine ⟨(g _ _ (by omega)).trans a,?_,(g _ _ (by omega)).trans b,
    (g _ _ (by omega)).trans c,(g _ _ (by omega)).trans d,?_⟩
  · intro j lo up
    exact (g _ _ (by omega)).trans
      (base (v:=Stream.wire [command s[i],.invert,.nand,.clear] _) w j lo up)
  rw [g _ _ (by omega),g _ _ (by omega),e]

end Rule30.Quad.Command.BobbinStation.Bank.Array
