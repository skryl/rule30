import Rule30.CopperGuardMarchBoard

/-!
The common tap really is at the selected moving command in both
executions. The high branch appends six ones. A single physical
edit both switches the whole future and rules out every parse of
the altered row with the original head, even at another rank.
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Queue.Binary (State Move parse age cost)
open Queue.Flare.Focus.Path (live)
open Pulse (Word)

variable (n : Nat) (b : Bool)

theorem advance (i : Nat) (l : live program (input n b) (i+1)) :
    let c := sender n b
    let t := stamp n b i
    let s := current n b i
    State c s t ∧ parse c 10 (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c [6,0,2,0,0,2] (c.row t) d ↔ d=k) ∧
      t+k=stamp n b (i+1) ∧ State c (CTS.next s) (t+k) := by
  have z := Queue.Binary.move (loaded n b) rfl l
  rw [show (Queue.Fast.raw program).length=10 by decide,
    show Queue.Fast.shape program=[6,0,2,0,0,2] by decide] at z
  exact z

theorem meeting :
    GuardMeet.Meeting program (sender n b) (input n b) (count n) (tick n) (pin n) := by
  refine ⟨rfl,lives _ _ _ (Or.inr (by unfold finish;omega)),?_,?_,?_⟩
  · obtain ⟨a,h⟩ := lengthInput n
    cases b <;> omega
  · change 384*stamp n b (count n)=_
    rw [sync];rfl
  change (sender n b).tap (rank n)+↑(tick n)=pin n
  rw [tap,position]

theorem launchAge : (sender n b).E+delay n=age (count n) (b::true::pairs (2*n)) :=
  launch n b

theorem event :
    let c := sender n b
    State c (current n b (count n)) (delay n) ∧
    parse c 10 (c.row (delay n)) (count n) (produced n b)=true ∧
    c.row (delay n) (c.tap (rank n))=b ∧
    ∀ d, Move c [6,0,2,0,0,2] (c.row (delay n)) d ↔
      d=cost program (count n) b (true::pairs (2*n)) := by
  obtain ⟨s,p,_⟩ := advance n b (count n) (lives _ _ _ (Or.inr (by unfold finish;omega)))
  rw [sync] at s p
  rw [generated] at p
  refine ⟨s,p,?_,?_⟩
  · rw [tap]
    change run (seed n b) (tick n) (ray n+↑(tick n))=_
    rw [position,(mounted ..).2]
  have z := (Queue.Binary.reaches (c:=sender n b) rfl (meeting n b).visit).2.2
  change (current n b (count n)).tape.length≤_ at z
  rw [generated] at z
  rw [←show Queue.Fast.shape program=[6,0,2,0,0,2] by decide]
  exact Queue.Binary.rawMove _ (loaded n b) (launchAge n b) z

theorem difference : CTS.next (current n b (count n))=
    cfg 1 ((true::pairs (2*n))++if b then List.replicate 6 true else []) := by
  rw [generated]
  cases b <;> simp [cfg,CTS.next,produced,program]

theorem readAt (i : Int) :
    (sender n b).row (delay n) i=run (seed n b) (tick n) (i+↑(tick n)) := rfl

theorem erased (k : Nat) (w : Word) :
    ¬parse (sender n b) 10 (fun i => trial n b (i+↑(tick n))) k (b::w)=true := by
  apply Queue.Binary.noHead (launchAge n b)
  rw [←show rank n=count n+1 from rfl,tap,swap]
  constructor
  · dsimp only
    rw [readAt,position,(mounted n (!b)).2,(mounted n b).2]
    cases b <;> decide
  intro i h
  rw [readAt]
  have g := cross n (i+↑(tick n)) (by have := position n;omega)
  cases b
  · exact g
  exact g.symm

theorem drained :
    let t := stamp n false (finish n)
    let c := sender n false
    State c (current n false (finish n)) t ∧ parse c 10 (c.row t) (finish n) []=true := by
  obtain ⟨a,e,l⟩ := Queue.Binary.reaches (c:=sender n false) rfl (active n)
  refine ⟨⟨_,a,e,l⟩,?_⟩
  have z := Queue.Binary.parsed _ e l (finish n) []
  rw [show (Queue.Fast.raw program).length=10 by decide] at z
  exact z.mpr ⟨rfl,(empty n).symm⟩

end Rule30.Copper.GuardMarch
