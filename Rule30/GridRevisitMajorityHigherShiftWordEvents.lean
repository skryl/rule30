import Rule30.GridRevisitMajorityHigherShiftWord

/-!
An exact local test at every ordinary tick, including the final
normal beat, plus a one-cell substitution lemma at any generated
digit. The index of the first nonzero digit is unrestricted.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open Diagonal (Tape)
open HiddenTile.Relay (put)
set_option maxHeartbeats 700000
set_option Elab.async false

variable {x : Row} {p : Int} {a b : Bool} {u w v : List Bool} {f : Tape} {t : Nat}

theorem broken_add (x : Row) (p : Int) (i j : Nat) :
    broken x p (i+j) ↔ broken (run x i) (p-↑i) j := by
  rw [broken,broken,run_add,show p-↑(i+j:Nat)=p-↑i-↑j by omega]

theorem Ready.events (h : Ready x p b w f) (l : t≤age w) :
    broken x p t ↔ ∃u v,w=u++true::v ∧ t=age u := by
  induction w generalizing x p t b with
  | nil =>
    have z : t=0 := by unfold age at l;simp at l;omega
    rw [z,broken,run,Int.natCast_zero,Int.sub_zero,Line.beat h]
    constructor
    · exact fun g=>False.elim (g rfl)
    rintro ⟨u,v,e,_⟩
    have q := congrArg List.length e
    simp at q;omega
  | cons a w ih =>
    have z := h.advance
    cases t with
    | zero =>
      rw [broken,run,Int.natCast_zero,Int.sub_zero,h.event]
      constructor
      · intro f
        exact ⟨[],w,by rw [f];rfl,rfl⟩
      rintro ⟨u,v,e,k⟩
      have q : u=[] := List.length_eq_zero_iff.mp (by unfold age at k;omega)
      rw [q] at e
      exact (List.cons.inj e).1
    | succ t =>
      cases t with
      | zero =>
        constructor
        · intro f
          exact False.elim (h.first.ordinary f)
        rintro ⟨u,v,_,k⟩
        unfold age at k;omega
      | succ j =>
        have d := ih z (t:=j) (by unfold age at *;rw [List.length_cons] at l;omega)
        rw [show j+1+1=2+j by omega,broken_add]
        change broken _ (p-2) _ ↔ _
        rw [d]
        constructor
        · rintro ⟨u,v,e,k⟩
          refine ⟨a::u,v,by rw [e,List.cons_append],?_⟩
          unfold age at *;rw [List.length_cons];omega
        rintro ⟨u,v,e,k⟩
        cases u with
        | nil => simp [age] at k
        | cons c u =>
          refine ⟨u,v,(List.cons.inj e).2,?_⟩
          unfold age at *
          rw [List.length_cons] at k
          omega

theorem Ready.occurs (h : Ready x p b w f) :
    (∃t,t≤age w ∧ broken x p t) ↔ found w=true := by
  constructor
  · rintro ⟨t,l,z⟩
    obtain ⟨u,v,rfl,_⟩ := (h.events l).mp z
    simp [found]
  intro e
  obtain ⟨i,m,d⟩ := List.any_eq_true.mp e
  have z : i=true := d
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  have l : age u≤age (u++i::v) := by rw [age,age,List.length_append];omega
  exact ⟨_,l,(h.events l).mpr ⟨u,v,by rw [z],rfl⟩⟩

theorem Ready.atDigit (h : Ready x p b (u++a::w) f) :
    let y := run x (age u+1)
    let j := p-↑(age u+1:Nat)
    (broken x p (age u) ↔ a=true) ∧ ¬broken x p (age u+1) ∧
      (y j,y (j+1))=(a,found u || b) := by
  have g := h.cut
  have q := g.first
  dsimp only
  rw [broken,broken,show p-↑(age u+1:Nat)=p-↑(age u)-1 by omega]
  exact ⟨g.event,q.ordinary,q.pair⟩

theorem Ready.earliest (h : Ready x p b (u++true::w) f) (d : found u=false) :
    (∀t<age u,¬broken x p t) ∧ broken x p (age u) ∧
    (run x (age u+1) (p-↑(age u+1:Nat)),run x (age u+1) (p-↑(age u+1:Nat)+1))=(true,b) := by
  have z := h.atDigit
  rw [d,Bool.false_or] at z
  refine ⟨?_,z.1.mpr rfl,z.2.2⟩
  intro t g e
  obtain ⟨v,r,k,l⟩ := (h.events (t:=t) (by rw [age,List.length_append];unfold age at g;omega)).mp e
  have y := congrArg (fun q => List.take u.length q) k
  have eq : v.length+1≤u.length := by unfold age at *;omega
  dsimp only at y
  rw [List.take_left,List.take_append_eq_append_take,List.take_of_length_le (by omega),
    show u.length-v.length=u.length-v.length-1+1 by omega,List.take_succ_cons] at y
  rw [show found u=found _ from congrArg found y] at d
  simp [found] at d

theorem Ready.replace (h : Ready x p b (u++a::w) f) (c : Bool) :
    let y := run x (age u+1)
    let j := p-↑(age u+1:Nat)
    Ready (step (put y j c)) (j-1) (c || (found u || b)) w f := by
  dsimp only
  rw [run,show p-↑(age u+1:Nat)=p-↑(age u)-1 by omega]
  exact (h.cut.first.write c).second

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
