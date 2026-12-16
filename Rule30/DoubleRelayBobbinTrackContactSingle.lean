import Rule30.DoubleRelayBobbinTrackContactMatch
import Rule30.DoubleRelayBobbinTrackTiming
import Rule30.DoubleRelayBobbinTrackTimingGeneration

/-! The eight-bit word 10000000 at phase zero recognizes an exact
singleton sweep, even when the observer does not know generation boundaries.
A high in a partial second generation has the wrong length modulo four.
In the first generation every fully consumed letter contributes at least
one four-bit switch to the new suffix. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Contact
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine State program start slot clock cost)
set_option Elab.async false

private theorem split_high (w : Word) (i : Nat) (h : (Weave.input w)[i]?=some true) :
    ∃u b v,w=u++b::v ∧ i=8*u.length+b.toNat := by
  induction w generalizing i with
  | nil => simp [Weave.input] at h
  | cons a w ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input] at h
    by_cases l : i<(Weave.letter a).length
    · rw [List.getElem?_append_left l] at h
      have e : ∀x (j : Fin (Weave.letter x).length),
          (Weave.letter x)[j.val]?=some true → j.val=x.toNat := by decide
      exact ⟨[],a,w,rfl,by simpa using e a ⟨i,l⟩ h⟩
    rw [List.getElem?_append_right (Nat.le_of_not_lt l)] at h
    obtain ⟨u,b,v,rfl,d⟩ := ih _ h
    refine ⟨a::u,b,v,rfl,?_⟩
    have e : (Weave.letter a).length=8 := by cases a <;> rfl
    rw [List.length_cons]
    omega

private theorem first_only (m : Machine) (s : State) (i : Nat)
    (l : i<8*s.2.length)
    (a : (iterateSource CTS.next (start m.compile s) i).tape=Weave.input [false]) :
    i=0 ∧ s.2=[false] := by
  have g := (Timing.cut (start m.compile s) i
    (by change i<(Weave.input s.2).length;rwa [Weave.length])).2
  rw [a] at g
  rcases s with ⟨p,w⟩
  obtain ⟨u,b,v,rfl,d⟩ := split_high w i g.symm
  let x := Weave.input u ++ List.replicate b.toNat false
  let y := true::(List.replicate (7-b.toNat) false ++ Weave.input v)
  have e : Weave.input (u++b::v)=x++y := by
    unfold x y
    rw [Weave.input,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    cases b <;> rfl
  have z := Code.passBy (p:=program m.compile) (slot p) x y
  rw [←e,show x.length=i by rw [List.length_append,List.length_replicate,Weave.length];exact d.symm,
    show (⟨slot p,Weave.input _⟩ : CTS.Config (program m.compile))=
      start m.compile (p,u++b::v) from rfl] at z
  rw [z] at a
  have k : (y++Code.emit (p:=program m.compile) (slot p) x).length=8 := congrArg List.length a
  rw [show x=Weave.input u ++ _ by rfl,Eight.emit.append,Weave.written] at k
  have n (q : Code.Position (program m.compile)) :
      Code.emit q (List.replicate b.toNat false)=[] := by cases b <;> rfl
  rw [n,List.append_nil,List.length_append,Weave.cost_middle] at k
  simp only [y,List.length_cons,List.length_append,List.length_replicate,Weave.length] at k
  have lt : b.toNat≤1 := by cases b <;> decide
  have vu : (u.flatMap (m.compile.write p)).length=0 := by omega
  have hu : u=[] := by
    cases u with
    | nil => rfl
    | cons a u =>
      simp only [List.flatMap_cons,List.length_append,Machine.compile,Machine.route,
        List.length_cons] at vu
      omega
  have hv : v=[] := List.length_eq_zero_iff.mp (by omega)
  have hb : b=false := by cases b <;> simp_all
  subst b u v
  exact ⟨d,rfl⟩

private theorem second_ne (c : Weave.Table) (p : Bool) (t : Weave.Script)
    (i : Nat) (l : i<(Weave.middle t).length) :
    (iterateSource CTS.next (Weave.pivot c p t) i).tape ≠ Weave.input [false] := by
  intro h
  obtain ⟨b,v,w,g⟩ := Timing.second_high c p t i l (by rw [h];rfl)
  rw [h] at g
  have a := congrArg List.length g
  rw [Weave.length,List.length_cons,List.length_nil,List.length_cons,List.length_append,
    List.length_append,List.length_replicate,Weave.cost_middle,Weave.length] at a
  have q := congrArg (·%4) a
  cases b <;> simp [Bool.toNat,Nat.add_mod,show 8*w.length%4=0 by omega] at q

theorem recognize (m : Machine) (s : State) (n : Nat)
    (p : (iterateSource CTS.next (start m.compile s) n).phase.val=0)
    (a : (iterateSource CTS.next (start m.compile s) n).tape=Weave.input [false]) :
    ∃i,n=clock m.compile s i ∧ m.state s i=(false,[false]) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have nz : s.2≠[] := by
      intro e
      have h := remaining (start m.compile s) (n:=0) ((Weave.empty _).mpr e) n
      rw [a,Weave.length,List.length_cons] at h
      omega
    by_cases l : n<8*s.2.length
    · obtain ⟨rfl,d⟩ := first_only m s n l a
      change (slot s.1).val=0 at p
      refine ⟨0,rfl,Prod.ext ?_ d⟩
      change s.1=false
      cases z : s.1
      · rfl
      · rw [z] at p
        exact False.elim ((by decide : (slot true).val≠0) p)
    by_cases r : n<cost m.compile s
    · rw [show n=8*s.2.length+(n-8*s.2.length) by omega,Code.plus,Weave.middleAt] at a
      exact False.elim (second_ne _ _ _ _ (by unfold cost at r;omega) a)
    have g : n-cost m.compile s<n := by
      have h := List.length_pos_iff.mpr nz
      unfold cost at r ⊢
      omega
    rw [show n=cost m.compile s+(n-cost m.compile s) by omega,Code.plus,
      Weave.step,m.exactly] at p a
    obtain ⟨i,d,b⟩ := ih _ g _ p a
    refine ⟨i+1,?_,?_⟩
    · rw [Timing.clock_succ,←d];omega
    · rw [Nat.add_comm i 1,m.advance];exact b

theorem phase_zero (m : Machine) (w : Word) (n : Nat)
    (a : (iterateSource CTS.next (start m.compile (false,w)) n).tape=Weave.input [false]) :
    (iterateSource CTS.next (start m.compile (false,w)) n).phase.val=n%8 := by
  obtain ⟨_,o⟩ := opens (p:=program m.compile) (w:=Weave.input w) (n:=n) (by
    change (iterateSource CTS.next (start m.compile (false,w)) n).tape ≠ []
    rw [a];decide)
  exact o.phase

theorem at_date (m : Machine) (w : Word) (n : Nat) :
    (n%8=0 ∧ (iterateSource CTS.next (start m.compile (false,w)) n).tape=Weave.input [false]) ↔
    ∃i,n=clock m.compile (false,w) i ∧ m.state (false,w) i=(false,[false]) := by
  constructor
  · rintro ⟨g,a⟩
    exact recognize m _ n ((phase_zero _ _ _ a).trans g) a
  rintro ⟨i,rfl,h⟩
  have e : (iterateSource CTS.next (start m.compile (false,w))
      (clock m.compile (false,w) i)).tape=Weave.input [false] := by rw [m.reached,h];rfl
  exact ⟨by rw [←phase_zero _ _ _ e,m.reached,h];rfl,e⟩

theorem long_enough (m : Machine) (s : State) (i : Nat) (g : (m.state s i).2≠[]) :
    i≤clock m.compile s i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have a := prior m s (i+1) g i (Nat.le_succ _)
    have b := List.length_pos_iff.mpr a
    rw [clock,m.simulated,cost]
    have := ih a
    omega

theorem hit (m : Machine) (w : Word) {i : Nat} (g : m.state (false,w) i=(false,[false])) :
    ∃n,i≤n ∧ n%8=0 ∧
      (iterateSource CTS.next (start m.compile (false,w)) n).tape=Weave.input [false] :=
  ⟨_,long_enough m _ i (by rw [g];decide),(at_date m w _).mpr ⟨i,rfl,g⟩⟩

theorem singleton (m : Machine) (w : Word) :
    (∃n,n%8=0 ∧ (iterateSource CTS.next (start m.compile (false,w)) n).tape=Weave.input [false]) ↔
    ∃i,m.state (false,w) i=(false,[false]) := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨i,_,g⟩ := (at_date m w n).mp h
    exact ⟨i,g⟩
  rintro ⟨i,g⟩
  obtain ⟨n,_,h⟩ := hit m w g
  exact ⟨n,h⟩

end Rule30.DoubleRelay.Bobbin.Track.Contact
