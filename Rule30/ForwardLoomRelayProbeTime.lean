import Rule30.ForwardLoomRelayProbeDiagnostic

/-! Every input command precedes contact. On positive tapes
the first marked moving launch precedes the first suffix command
even when the source needs several generations. -/
namespace Rule30.ForwardLoom.RelayAll.Probe
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (program target)
open Focus.Path (state live elapsed)

theorem initial (w : Word) : live program w w.length := by
  intro i h
  have g := Focus.complete program (w.take i) (w.drop i)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left (Nat.le_of_lt h)] at g
  change ¬(iterateSource CTS.next (CTS.initial program w) i).tape=[]
  rw [g]
  simp [Focus.cfg]
  intro z
  omega

theorem transit (w : Word) (i : Nat) (h : i<w.length) :
    let c := clock w
    let n := elapsed program w i
    let s := state program w i
    n<(pick w).age ∧ c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove [1,1,2] (c.row n) d ↔ d=t) ∧
        n+t=elapsed program w (i+1) ∧ c.State (CTS.next s) (n+t) := by
  have a : (pick w).age=elapsed program w w.length := by
    apply Nat.add_left_cancel (n:=launch 0 w)
    rw [arrives,(Focus.Path.reaches (initial w)).2,after]
    rfl
  exact ⟨a.symm ▸ Focus.Path.earlier (loaded w) rfl (initial w) h,
    moving _ _ (fun j l => initial w j (by omega))⟩

theorem total (w : Word) (h : Clear 0 w (bound w.length)) : ¬marked w := by
  have g := Clear.sweep 0 w [] (2*w.length+4) (by
    rw [List.append_nil,show w.length+(2*w.length+4)=bound w.length by rw [bound];omega]
    exact h)
  rw [List.nil_append] at g
  have a := Clear.last _ _ (g.2.shorter (Nat.add_le_add_right (limit 0 w) 4))
  exact fun e => ((RelayAll.first w).mp e).elim (by rw [g.1];simp) a

theorem firstBy (w : Word) (h : marked w) :
    ∃ i<bound w.length,target.marked (state program w i) ∧ Couple.Path target w i := by
  classical
  have a : ∃ i<bound w.length,target.marked (state program w i) := by
    apply Classical.byContradiction
    intro f
    exact total w (fun i g z => f ⟨i,g,z⟩) h
  have m (n : Nat) (e : ∃ i<n,target.marked (state program w i)) :
      ∃ i<n,target.marked (state program w i) ∧ Couple.Path target w i := by
    induction n with
    | zero => simp at e
    | succ n ih =>
      by_cases u : ∃ i<n,target.marked (state program w i)
      · obtain ⟨i,l,b,c⟩ := ih u
        exact ⟨i,by omega,b,c⟩
      obtain ⟨i,l,b⟩ := e
      refine ⟨i,l,b,fun j g => ⟨?_,fun z => u ⟨j,by omega,z⟩⟩⟩
      intro z
      rw [state,show i=j+(i-j) by omega,Focus.Path.plus] at b
      exact Queue.silent (p:=target) z _ b
  exact m _ a

theorem timing (w : Word) (i : Nat) (l : i≤bound w.length) :
    Couple.stamp target w i<(pick w).dataTick ∧ (pick w).dataTick<(pick w).signal := by
  have h : Couple.stamp target w i≤budget w.length := Couple.bounded target w _ _ l
  rw [ProbePlan.dataTick,ProbePlan.signal]
  have g := padded w
  omega

theorem chronological (w : Word) (h : marked w) :
    ∃ i<bound w.length,
      let c := clock w
      let n := elapsed program w i
      let s := state program w i
      Couple.Path target w i ∧ target.marked s ∧
      c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧ c.Mark 3 1 (c.row n) ∧
      16*n<(pick w).dataTick ∧ (pick w).dataTick<(pick w).signal ∧
      Rotor.Front.Pair.Compass.Queue.Flare.first (code.row w) (pick w).signal := by
  obtain ⟨i,l,m,a⟩ := firstBy w h
  obtain ⟨g,u⟩ := Focus.Path.reaches a.live
  have q : (clock w).E+elapsed program w i=launch (3*i) (state program w i).tape := u
  have r : (clock w).State (state program w i) (elapsed program w i) := ⟨3*i,g,q⟩
  obtain ⟨d,f⟩ := timing w i (Nat.le_of_lt l)
  exact ⟨i,l,a,m,r,((clock w).parsed q ..).mpr ⟨rfl,rfl⟩,
    ((clock w).mark (p:=target) r).mp m,d,f,(result w).1 h⟩

end Rule30.ForwardLoom.RelayAll.Probe
