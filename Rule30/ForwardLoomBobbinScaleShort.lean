import Rule30.ForwardLoomBobbinScaleCheck

/-! The direct replay prefix behaves uniformly for arbitrarily long
registers. Its zero branch drains and its positive branch preserves
the decremented register indefinitely in the phase-four alphabet. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Scale.Short
open Action (act below rep)
open HiddenTile.Ivy.Fifo (line)

def layout := front++letters.flatMap slot++back
def inside := west++letters.flatMap Exact.west++east

theorem places (u : Tape) : Maps fixed fixed (u.flatMap slot) (u.flatMap Exact.west) := by
  induction u with
  | nil => exact ⟨Action.none _,rfl⟩
  | cons r u ih => exact (ready r).join ih

theorem enter : Front 4 layout lead inside := by
  have e := (entry.join (places letters)).join endPart
  exact ⟨e.1,e.2⟩

theorem Maps.once {p q : Digit} {a b : Tape} (h : Maps [p] [q] a b) :
    send p a=⟨q,b⟩ := by
  have f : [(send p a).write]=[q] := h.1
  have g : (send p a).ones=b := h.2
  exact (congrArg (fun z => State.mk z (send p a).ones)
    (List.cons.inj f).1).trans (congrArg (State.mk _) g)

theorem select (b : Bool) :
    Maps (middle5 b) (middle5 b) (letters.flatMap Exact.west) (if b then [] else tailWord) := by
  have l := payload.once
  have g (b : Bool) :
      Exact.passes (Exact.phaseOf b) 4 (letters.flatMap Exact.west)
        (if b then [] else letters)=true := by
    cases b
    · exact (Exact.path letters).1
    exact (Exact.path letters).2.1
  have h := balanced (g b)
  have f : middle5 b=List.replicate 4 (Exact.phaseOf b)++[Exact.phaseOf b] := rfl
  have e : send (Exact.phaseOf b) (if b then [] else letters)=
      ⟨Exact.phaseOf b,if b then [] else tailWord⟩ := by
    cases b
    · exact l
    rfl
  rw [Maps,f,Action.extend,Action.below.append,h.1,h.2,act,below,e]
  exact ⟨rfl,rfl⟩

theorem path (b : Bool) :
    Maps (inlet b) (outlet b) inside (if b then [] else tailWord) := by
  obtain ⟨u,v,w,y⟩ := adapter b
  have a : Maps (inlet b) (middle5 b) west [] := ⟨u,v⟩
  have d : Maps (middle5 b) (outlet b) east [] := ⟨w,y⟩
  have e := (a.join (select b)).join d
  rw [List.nil_append,List.append_nil] at e
  exact e

theorem fires :
    turns (start layout 2) 15=⟨0,[]⟩ := by
  have g : 2::act remnant (outlet true)=inlet true++[3] ∧
      below remnant (outlet true)=[3,3] := by decide +kernel
  have a := path true
  have u := joined a.1 g.1
  rw [a.2,g.2] at u
  have h : turns ⟨2,inside++remnant⟩ 5=⟨3,[3,3]⟩ := u
  rw [show 15=9+5+1 by rfl,turns.add,turns.add,enter.small,h]
  rfl

theorem returns (n : Nat) :
    turns (start layout (5*n)) 35=start [] n := by
  have a := path false
  have c := copies active n
  have g : 0::act (rep block n) (outlet false)=inlet false++[0] := by rw [c.1];rfl
  have z := joined a.1 g
  rw [a.2,c.2] at z
  have h : turns ⟨0,inside++rep block n⟩ 5=⟨0,tailWord++rep ring n⟩ := z
  have e : Front 0 tailWord finish [] := ⟨last.1,last.2⟩
  have k := copies finalStep n
  rw [show 35=9+5+finish.length by rfl,turns.add,turns.add,enter.large,h,e.run k.1,k.2]
  rfl

theorem safe (m : Nat) : Depth.Open (unary (m+1)) := by
  refine ⟨List.cons_ne_nil _ _,?_⟩
  intro r l
  induction m with
  | zero =>
    have h : r=4 := List.mem_singleton.mp l
    rw [h];decide
  | succ m ih =>
    change r∈4::unary (m+1) at l
    rcases List.mem_cons.mp l with h|h
    · rw [h];decide
    exact ih h

theorem exactHalt (k : Nat) :
    (∃t,line source (input layout (size k)) t=[]) ↔ k=0 := by
  cases k with
  | zero =>
    rw [drops _ _ 15,show size 0=2 by rfl,fires]
    exact iff_of_true ⟨0,rfl⟩ rfl
  | succ k =>
    rw [drops _ _ 35,size.succ,returns]
    apply iff_of_false _ (Nat.succ_ne_zero _)
    have g : 0<size k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt g)
    rw [e]
    rintro ⟨n,h⟩
    exact Depth.survives _ (safe m) n h

end Rule30.ForwardLoom.Bobbin.Fifo.Scale.Short
