import Rule30.DoubleRelayBobbinTrackLatchEmitter
import Rule30.DoubleRelayBobbinTrackSingletonBound

/-! Before a simulated halt, a trajectory avoiding singletons
always carries at least two positive bits. From the latch onward,
there is exactly one positive bit in a tape of length at most 19. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Width
open HiddenTile.Ivy.Fifo (Word)
open Weave (State Machine)
open Shape (highs highs_add high_letters)
set_option Elab.async false

variable {P : Word}

private theorem written (P : Word) (i : Fin 8) (e : i.val%4≤1) :
    1≤highs ((table P).rules i) := by
  have z : i=0 ∨ i=1 ∨ i=4 ∨ i=5 := by omega
  rcases z with rfl|rfl|rfl|rfl
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  have a : (table P).rules (5 : Fin 8) = P.flatMap Shape.bit ++ suffix := by
    have u := rules P
    change [_,_,_,_,_,(table P).rules (5:Fin 8),_,_] = _ at u
    exact congrArg (fun x : List Word => x[5]?.getD []) u
  rw [a,highs_add]
  exact Nat.le_add_left _ _

private theorem small (P : Word) (i : Fin 8) (h : i.val≠5) :
    highs ((table P).rules i)≤1 := by
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6 ∨ i=7 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

private theorem no_increase {x : CTS.Config (table P)} (g : ¬Active x 5) :
    highs (CTS.next x).tape≤highs x.tape := by
  rw [CTS.next]
  cases e : x.tape with
  | nil => rw [e];exact Nat.le_refl _
  | cons b u =>
    rw [show highs (b::u)=highs [b]+highs u from highs_add [b] u]
    cases b
    · exact Nat.le_add_left _ _
    have d : x.phase.val≠5 := fun h => g ⟨h,by rw [e];rfl⟩
    change highs (u++(table P).rules x.phase)≤1+highs u
    rw [highs_add,Nat.add_comm 1]
    exact Nat.add_le_add_left (small P x.phase d) _

private theorem add_high {x : CTS.Config (table P)}
    (e : x.tape.head?=some true → x.phase.val%4≤1) :
    highs x.tape≤highs (CTS.next x).tape := by
  rw [CTS.next]
  cases t : x.tape with
  | nil => rw [t];exact Nat.le_refl _
  | cons b w =>
    rw [show highs (b::w)=highs [b]+highs w from highs_add [b] w]
    cases b
    · change 0+highs w≤highs w;omega
    have z := written P x.phase (e (by rw [t];rfl))
    change 1+highs w≤highs (w++_)
    rw [highs_add,Nat.add_comm 1]
    exact Nat.add_le_add_left z _

private theorem residue {x : CTS.Config (table P)} {i k : Nat}
    (a : Triple.Aligned k x.tape) (b : x.phase.val%4=0)
    (l : i<x.tape.length) (g : High x i) :
    let m := (iterateSource CTS.next x i).phase.val%4
    m=k ∨ m=k+1 := by
  obtain ⟨h,d⟩ := Timing.cut x i l
  have f := (a.2 i (d.symm.trans g)).2
  rw [h]
  change (x.phase.val+i)%8%4=k ∨ (x.phase.val+i)%8%4=k+1
  omega

theorem rises (P : Word) (s : State) {i : Nat} (d : i≤8*s.2.length) :
    s.2.length≤highs (iterateSource CTS.next (Weave.start (machine P).compile s) i).tape := by
  induction i with
  | zero => change s.2.length≤highs (Weave.input s.2);rw [high_letters];exact Nat.le_refl _
  | succ i ih =>
    rw [iter_next]
    apply Nat.le_trans (ih (by omega))
    apply add_high
    intro g
    have e : (Weave.slot s.1).val%4=0 := by cases s.1 <;> rfl
    have a := residue (P:=P) (x:=Weave.start (machine P).compile s) (i:=i)
      (Triple.first s.2) e (by change _<(Weave.input s.2).length;rw [Weave.length];omega) g
    dsimp only at a
    omega

theorem falls (P : Word) (p : Bool) (t : Weave.Script) {i j : Nat} (l : i≤j)
    (d : j≤(Weave.middle t).length) :
    highs (iterateSource CTS.next (Weave.pivot (machine P).compile p t) j).tape ≤
      highs (iterateSource CTS.next (Weave.pivot (machine P).compile p t) i).tape := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero l];exact Nat.le_refl _
  | succ j ih =>
    by_cases r : i=j+1
    · rw [r];exact Nat.le_refl _
    rw [iter_next]
    refine Nat.le_trans (no_increase ?_) (ih (by omega) (by omega))
    intro g
    have e : (Weave.slot p).val%4=0 := by cases p <;> rfl
    have a := residue (P:=P) (x:=Weave.pivot (machine P).compile p t) (i:=j)
      (Triple.second t) e (by change _<(Weave.middle t).length;omega) g.2
    dsimp only at a
    rw [g.1] at a
    contradiction

theorem live_count (P : Word) (s : State) (h : ∀k,2≤((machine P).state s k).2.length)
    (i : Nat) :
    2≤highs (iterateSource CTS.next (Weave.start (machine P).compile s) i).tape := by
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    let c := (machine P).compile
    let t := Weave.stream c s
    have l : 2≤s.2.length := h 0
    by_cases r : i≤8*s.2.length
    · exact Nat.le_trans l (rises P s r)
    have g (k : Nat) : 2≤((machine P).state ((machine P).turn s) k).2.length := by
      have y := h (1+k)
      rw [Weave.Machine.advance] at y
      exact y
    by_cases u : i≤Weave.cost c s
    · rw [show i=8*s.2.length+(i-8*s.2.length) by omega,Code.plus,Weave.middleAt]
      have d : i-8*s.2.length≤(Weave.middle t).length := by
        change i≤8*s.2.length+(Weave.middle t).length at u
        omega
      apply Nat.le_trans _ (falls P s.1 t d (Nat.le_refl _))
      let y := Weave.pivot c s.1 t
      have e : iterateSource CTS.next y y.tape.length =
          Weave.start c ((machine P).turn s) := by
        rw [Code.cycle]
        change Code.pass (Weave.pivot _ _ _) = _
        rw [Weave.second]
        exact congrArg (Weave.start c) ((machine P).exactly s)
      change 2≤highs (iterateSource CTS.next y y.tape.length).tape
      rw [e]
      change 2≤highs (Weave.input _)
      rw [high_letters]
      exact g 0
    have p : 0<Weave.cost c s := by unfold Weave.cost;omega
    rw [show i=Weave.cost c s+(i-Weave.cost c s) by omega,Code.plus,Weave.step]
    rw [show Weave.turn c s=(machine P).turn s from (machine P).exactly s]
    exact ih _ (by omega) _ g


theorem ongoing {v : Word} {H : Prop} (h : Emitter P v H) (e : ¬H) (i : Nat) :
    2≤highs (iterateSource CTS.next (initial P v) i).tape := by
  have a : v≠[] := fun x => h.ongoing 0 ((Weave.empty v).mpr x)
  apply live_count P (false,v) _ i
  intro k
  have g := thick P (false,v) a k
  have l : ((machine P).state (false,v) k).2.length≠1 := fun y =>
    e (h.explicit.mp ((occurs P (false,v) a).mpr ⟨k,y⟩))
  omega

private theorem no_emit {q : CTS.Program} (i : Code.Position q) (v : Word)
    (h : highs v=0) : Code.emit i v=[] := by
  induction v generalizing i with
  | nil => rfl
  | cons b v ih =>
    rw [show highs (b::v)=highs [b]+highs v from highs_add [b] v] at h
    cases b
    · exact ih _ (by omega)
    change 1+highs v=0 at h
    omega

private theorem between {q : CTS.Program} (x : CTS.Config q) (i : Nat)
    (d : i≤x.tape.length) (a : highs x.tape=1) (b : highs (Code.pass x).tape=1)
    (t : x.tape.length≤19) (u : x.tape.length+(Code.pass x).tape.length≤20) :
    highs (iterateSource CTS.next x i).tape=1 ∧
    (iterateSource CTS.next x i).tape.length≤19 := by
  rcases x with ⟨p,w⟩
  change i≤w.length at d
  change highs (Code.emit (p:=q) p w)=1 at b
  change w.length+(Code.emit (p:=q) p w).length≤20 at u
  change highs w=1 at a
  change w.length≤19 at t
  let r := w.take i
  let s := w.drop i
  have e : r++s=w := List.take_append_drop _ _
  have l : r.length=i := by rw [show r=w.take i by rfl,List.length_take,Nat.min_eq_left d]
  have m := Code.passBy (p:=q) p r s
  rw [e,l] at m
  rw [m]
  change highs (s++Code.emit (p:=q) p r)=1 ∧ (s++Code.emit (p:=q) p r).length≤19
  rw [highs_add,List.length_append]
  rw [←e,highs_add] at a
  rw [←e,List.length_append] at t
  by_cases z : highs r=0
  · rw [no_emit p r z,List.length_nil,show highs []=0 by rfl];omega
  have v : highs s=0 := by omega
  have f : 0<r.length := List.length_pos_iff.mpr (fun g => z (by rw [g];rfl))
  rw [←e,Eight.emit.append,no_emit _ s v,List.append_nil] at b
  rw [←e,List.length_append,Eight.emit.append,no_emit _ s v,List.append_nil] at u
  omega

private theorem block (P : Word) (p : Bool) (i : Nat) (l : i<20) :
    highs (iterateSource CTS.next (Weave.start (machine P).compile (p,[false])) i).tape=1 ∧
    (iterateSource CTS.next (Weave.start (machine P).compile (p,[false])) i).tape.length≤19 := by
  by_cases d : i≤8
  · apply between
    · exact d
    · rfl
    · rw [Weave.first];cases p <;> rfl
    · exact (by decide : 8≤19)
    · rw [Weave.first];cases p <;> exact Nat.le_refl _
  have v := Weave.middleAt (machine P).compile (p,[false])
  rw [show 8*(p,[false]).2.length=8 from rfl] at v
  rw [show i=8+(i-8) by omega,Code.plus,v]
  apply between
  · cases p <;> change i-8≤12 <;> omega
  · cases p <;> rfl
  · rw [Weave.second];cases p <;> rfl
  · cases p <;> exact (by decide : 12≤19)
  · rw [Weave.second];cases p <;> exact Nat.le_refl _

theorem locked (P : Word) (i : Nat) :
    highs (iterateSource CTS.next (seed P) i).tape=1 ∧
    (iterateSource CTS.next (seed P) i).tape.length≤19 := by
  rw [←Nat.div_add_mod i 40,Code.plus,cycle]
  by_cases l : i%40<20
  · exact block P false _ l
  rw [show i%40=20+(i%40-20) by omega,Code.plus,seed,half]
  exact block P true _ (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Width
