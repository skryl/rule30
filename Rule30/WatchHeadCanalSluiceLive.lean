import Rule30.WatchHeadCanalSluiceClock

/-! Command counts and generation dates on the same moving clock
whose physical head passes through the inlet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open Fast (Clock)
open Flare.Focus.Path (state elapsed)

theorem Batch.launch {q : Clock} {x y : CTS.Config program}
    {i k : Nat} (h : Batch x k y) (l : q.Loaded program) (s : q.State x i) :
    ∃ j, i+k≤j ∧ Age.Run program q i k j ∧ q.State y j := by
  induction k generalizing x i with
  | zero => exact ⟨i,by omega,.ready _,h.endAt ▸ s⟩
  | succ k ih =>
    obtain ⟨u,g⟩ := (q.rawTransition l s).1.mpr (h.legal 0 (by omega)).1
    obtain ⟨r,t⟩ := (q.rawTransition l s).2 u g
    have a : Batch (CTS.next x) k y := ⟨h.endAt,fun m w => h.legal (m+1) (by omega)⟩
    obtain ⟨j,b,d,e⟩ := ih a t
    exact ⟨j,by omega,.step (.inr ⟨l,g⟩) d,e⟩

variable (xs : Word) (c : Bool)

theorem reports (i : Nat) :
    (clock xs c).RawReport [4,1,5,0] 3 i 0 ↔ goal.marked (state program (raw xs c) i) :=
  ((clock xs c).rawMarkedStep (p:=goal) (loaded xs c)
    ((clock xs c).start (p:=program) (w:=raw xs c) rfl) i).symm

theorem live :
    index xs≤age xs ∧ Age.Run program (clock xs true) 0 (index xs) (age xs) ∧
      (clock xs true).State (onThree payload) (age xs) := by
  have st := (clock xs true).start (p:=program) (w:=raw xs true) rfl
  obtain ⟨j,b,g,e⟩ := (path xs).launch (loaded xs true) st
  have a := g.launch (j:=0) (w:=raw xs true) (by rw [Nat.add_zero];rfl)
  rw [Nat.zero_add,Latch.Scan.start] at a
  change (clock xs true).E+j=Queue.launch (address xs)
    (iterateSource CTS.next (start xs true) (index xs)).tape at a
  rw [(path xs).endAt] at a
  have z : j=age xs := Nat.add_left_cancel (a.trans (positiveRank xs).symm)
  exact z ▸ (show index xs≤j ∧ Age.Run program (clock xs true) 0 (index xs) j ∧
    (clock xs true).State (onThree payload) j from ⟨by omega,g,e⟩)

theorem advancing (i : Nat) (h : i≤index xs) :
    let q := clock xs true
    let x := state program (raw xs true) i
    let u := elapsed program (raw xs true) i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove [4,1,5,0] (q.row u) d ↔ d=t) ∧
      u+t=elapsed program (raw xs true) (i+1) ∧ q.State (CTS.next x) (u+t) := by
  apply Flare.Focus.Path.move (loaded xs true) (w:=raw xs true) rfl
  intro j l
  by_cases e : j<index xs
  · exact active xs j e
  rw [show j=index xs by omega]
  change ¬CTS.halted (iterateSource CTS.next (start xs true) (index xs))
  rw [(path xs).endAt]
  change ¬([true,false,true] : Word)=[]
  decide

theorem generated :
    let x := state program (raw xs true) (index xs-9)
    x.phase.val=2 ∧ x.tape=[true,false,false,false,false,false] ∧
    (CTS.next x).tape=[false,false,false,false,false]++child ∧
    iterateSource CTS.next (CTS.next x) 8=onThree payload := by
  have h : state program (raw xs true) (index xs-9)=iterateSource CTS.next (onThree child) 3 := by
    rw [show index xs-9=4*(xs.length+weight xs)+3+3 by unfold index;omega]
    change iterateSource CTS.next (start xs true) (4*(xs.length+weight xs)+3+3)=_
    rw [Latch.Scan.add,(prelude xs true).endAt]
    rfl
  rw [h]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem exhausted :
    let u := 4*(xs.length+weight xs)+3
    CTS.halted (state program (raw xs false) u) ∧
      (∀i<u,¬CTS.halted (state program (raw xs false) i)) ∧
      ∀i,¬(clock xs false).RawReport [4,1,5,0] 3 i 0 := by
  refine ⟨?_,fun i h => ((prelude xs false).legal i h).1,?_⟩
  · change CTS.halted (iterateSource CTS.next (start xs false) (4*(xs.length+weight xs)+3))
    rw [(prelude xs false).endAt]
    rfl
  intro i g
  exact Bool.false_ne_true ((decision xs false).mp ⟨i,(reports xs false i).mp g⟩)

theorem weightChoice (m j : Nat) (h : j≤m) :
    ∃xs : Word,xs.length=m ∧ index xs=4*(m+j)+15 := by
  have a (n : Nat) : weight (List.replicate n false)=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,weight,ih];rfl
  have b (n : Nat) : weight (List.replicate n true++List.replicate (m-j) false)=n := by
    induction n with
    | zero => simp [a]
    | succ n ih => rw [List.replicate_succ,List.cons_append,weight,ih];simp [Nat.add_comm]
  refine ⟨List.replicate j true++List.replicate (m-j) false,?_⟩
  simp only [index,b,List.length_append,List.length_replicate]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
