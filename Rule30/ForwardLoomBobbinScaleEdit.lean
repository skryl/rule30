import Rule30.ForwardLoomBobbinScaleShort
import Rule30.ForwardLoomBobbinSpoolErase

/-! Between the two generated highs of the zero branch, set one
ordinary low cell to high. The next generation now contains a single
residue-zero command that renews itself for all future sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Scale.Short
open HiddenTile.Ivy.Fifo (Word line)

theorem gap (p : Digit) (w : Word) (h : scan p w=⟨3,[3]⟩) (ne : p≠3) :
    ∃a b,w=a++false::b ∧ scan p (a++true::b)=⟨3,[2,3]⟩ := by
  induction w generalizing p with
  | nil => cases congrArg State.ones h
  | cons x w ih =>
    cases x with
    | true =>
      have c : p::(scan (p+1) w).ones=[3] := congrArg State.ones h
      exact False.elim (ne (List.cons.inj c).1)
    | false =>
      change scan (p+1) w=_ at h
      by_cases z : p+1=3
      · have e := (by decide : ∀p : Digit,p+1=3 → p=2) p z
        refine ⟨[],w,rfl,?_⟩
        change pre [p] (scan (p+1) w)=_
        rw [h,e];rfl
      obtain ⟨a,b,g,f⟩ := ih _ h z
      exact ⟨false::a,b,by rw [g];rfl,f⟩

theorem insert (p : Digit) (w : Word) (h : scan p w=⟨3,[3,3]⟩) :
    ∃a b,w=a++false::b ∧ scan p (a++true::b)=⟨3,[3,2,3]⟩ := by
  induction w generalizing p with
  | nil => cases congrArg State.ones h
  | cons x w ih =>
    cases x with
    | false =>
      obtain ⟨a,b,g,f⟩ := ih (p+1) h
      exact ⟨false::a,b,by rw [g];rfl,f⟩
    | true =>
      have c : p::(scan (p+1) w).ones=[3,3] := congrArg State.ones h
      obtain ⟨rfl,v⟩ := List.cons.inj c
      have d : (scan (3+1) w).write=3 := congrArg State.write h
      have e : scan (3+1) w=⟨3,[3]⟩ :=
        (congrArg (fun s=>State.mk s (scan (3+1) w).ones) d).trans
          (congrArg (State.mk _) v)
      obtain ⟨a,b,g,f⟩ := gap _ _ e (by decide)
      refine ⟨true::a,b,by rw [g];rfl,?_⟩
      change pre [3] (scan (3+1) (a++true::b))=_
      rw [f];rfl

def original := input layout 2
def date := stamp original 16

theorem generated : read original date=⟨3,[3,3]⟩ := by
  have g : 2::Action.act remnant (outlet true)=inlet true++[3] ∧
      Action.below remnant (outlet true)=[3,3] := by decide +kernel
  have a := path true
  have u := joined a.1 g.1
  rw [a.2,g.2] at u
  have h : turns ⟨2,inside++remnant⟩ 5=⟨3,[3,3]⟩ := u
  have l := run layout 2 (9+5)
  rw [turns.add,enter.small,h] at l
  exact l

theorem renews (n : Nat) : turns ⟨3,[3,2,3]⟩ (n+1)=⟨0,[0]⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turns,ih];rfl

theorem veto :
    (∃t,line source original t=[]) ∧
    ∃a b y,line source original date=a++false::b ∧
      line source y date=a++true::b ∧
      (∀m,read y (Spool.onwards y date (m+1))=⟨0,[0]⟩) ∧
      ∀t,line source y t≠[] := by
  refine ⟨(exactHalt 0).mpr rfl,?_⟩
  obtain ⟨a,b,h,g⟩ := insert _ _ generated
  let y := zeros date++(a++true::b)
  have f (m : Nat) : read y (Spool.onwards y date (m+1))=⟨0,[0]⟩ := by
    rw [show y=zeros date++(a++true::b) by rfl,(Spool.restart _ _ _).2,g,renews]
  refine ⟨a,b,y,h,(Spool.restart _ _ 0).1,f,?_⟩
  intro t z
  have alive (m : Nat) : line source y (Spool.onwards y date (m+1))≠[] := by
    intro l
    have g := f m
    rw [read,l,scan] at g
    cases congrArg State.ones g
  have d : t≤Spool.onwards y date (t+1) := by
    clear z
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have k := List.length_pos_iff.mpr (alive t)
      rw [Spool.onwards]
      omega
  have v := blank y t (Spool.onwards y date (t+1)-t) z
  rw [Nat.add_sub_of_le d] at v
  exact alive t v

end Rule30.ForwardLoom.Bobbin.Fifo.Scale.Short
