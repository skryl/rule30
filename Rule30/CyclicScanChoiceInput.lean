import Rule30.CyclicScanChoiceRoute

/-! A length-only handoff puts the first input letter in the
14th panel cell while the entire remaining bank supplies the 31st.
Changing the first letter gives a Hamming distance of exactly one
between the two whole reached rows. -/
namespace Rule30.CyclicScan.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def target (n : Nat) (b : Bool) := lay (station n) 4 (word b)
def setup (p : Input) (n : Nat) (b : Bool) :=
  CyclicScan.Canal.load p (portAt n) (target n b)
def after (p : Input) (n : Nat) (b : Bool) := run (setup p n b) (Gate.stage p.length)

theorem incoming (p : Input) (n : Nat) (b : Bool) :
    Face (after p n b) (station n) b ∧ after p n b (portAt n)=Gate.survives p := by
  obtain ⟨q,f,e⟩ := CyclicScan.Canal.handoff p (portAt n) (target n b)
  refine ⟨⟨?_,?_⟩,e⟩
  · intro i
    rw [after,setup,q _ (by unfold portAt station CyclicScan.Canal.contact;omega),target]
    exact lower _ _ _ i
  intro i l
  by_cases g : i=29
  · rw [g,show station n+1+↑(29:Nat)=portAt n-1 by
      unfold portAt station CyclicScan.Canal.contact;omega,after,setup,f]
    cases b <;> decide
  rw [after,setup,q _ (by unfold portAt station CyclicScan.Canal.contact;omega),target,
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper]

theorem eastern (p : Input) (n : Nat) (b c : Bool) (i : Int) (l : portAt n-1≤i) :
    after p n b i=after p n c i := by
  have h := CyclicScan.Canal.above p (portAt n) (target n b) (Gate.stage p.length)
    (i-↑(Gate.stage p.length)) (by unfold Gate.lip Gate.write;omega)
  rw [←CyclicScan.Canal.above p (portAt n) (target n c) _ _
    (by unfold Gate.lip Gate.write;omega),Ruler.frame,Ruler.frame,Int.sub_add_cancel] at h
  exact h

theorem toggle (p : Input) (n : Nat) (b : Bool) :
    CyclicBank.edit (after p n b) (offset n)=after p n (!b) := by
  funext i
  have g := (incoming p n b).1
  have f := (incoming p n (!b)).1
  by_cases e : i=offset n
  · rw [e,CyclicBank.edit,if_pos rfl,offset,g.real,f.real]
  rw [CyclicBank.edit,if_neg e]
  by_cases l : i≤station n
  · obtain ⟨j,rfl⟩ : ∃ j : Nat, i=station n-↑j := ⟨(station n-i).toNat,by omega⟩
    rw [g.1,f.1]
  by_cases m : portAt n-1≤i
  · exact eastern p n _ _ i m
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=station n+1+↑j := ⟨(i-station n-1).toNat,by omega⟩
  have h : j<30 := by unfold station portAt CyclicScan.Canal.contact at *;omega
  have k : j≠13 := by unfold offset at e;omega
  have v : ∀ x : Bool, ∀ j : Fin 30, j.val≠13 →
      (word x).testBit j.val=(word (!x)).testBit j.val := by decide +kernel
  rw [←g.2 _ h,←f.2 _ h]
  exact v b ⟨j,h⟩ k

theorem live (p : Input) (r : Nat) (b : Bool) :
    let n := CyclicScan.Canal.span r p.length
    Bridge (run (setup p n b)) (Gate.stage p.length) n b := by
  have u := CyclicScan.Canal.common r p.length
  have q := (incoming p (CyclicScan.Canal.span r p.length) b).1
  refine ⟨u,?_,?_,q,fun _ => run_add _ _ _⟩
  · unfold CyclicScan.Canal.span CyclicScan.Canal.length;omega
  intro t l
  exact u.protected q.1 (by omega)

end Rule30.CyclicScan.Choice
