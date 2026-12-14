import Rule30.WatchHeadSlotsRead

/-!
Each positive decision counts one unit of the previous allocation.
Exactly d such decisions finish the count, whatever the bitmap.
The next fee always exceeds the previous one, so both the stored
amounts and their *difference* attain arbitrarily large values.
-/
namespace Rule30.HeadSlots
open HeadRates (shift)

variable {x : Row} {r n : Nat} {s : State}

theorem countdown (s : State) :
    s.visit s.gap=⟨s.slots,0⟩ ∧ s.elapsed s.gap=46*(2^s.gap-1) := by
  obtain ⟨x,d⟩ := s
  change State.visit ⟨x,d⟩ d=_ ∧ State.elapsed ⟨x,d⟩ d=46*(2^d-1)
  induction d with
  | zero => simp [State.visit,State.elapsed]
  | succ d ih =>
    have split (s : State) (i : Nat) :
        s.visit (i+1)=s.next.visit i ∧
        s.elapsed (i+1)=s.ticks+s.next.elapsed i := by
      induction i with
      | zero => simp [State.visit,State.elapsed]
      | succ i k =>
        rw [State.visit,State.elapsed,k.1,k.2,State.visit,State.elapsed,Nat.add_assoc]
        exact ⟨rfl,rfl⟩
    obtain ⟨a,b⟩ := split ⟨x,d+1⟩ d
    rw [a,b,show State.next ⟨x,d+1⟩=⟨x,d⟩ by simp [State.next],ih.1,ih.2]
    have := Nat.two_pow_pos d
    simp only [State.ticks,State.blocks,Nat.add_sub_cancel,Nat.pow_succ]
    exact ⟨trivial,by omega⟩

theorem Engine.complete (h : Engine x r n s) :
    let t := 46*(2^s.gap-1)
    Engine (Rule30.run x t) (r+t) n ⟨s.slots,0⟩ := by
  have a := h.run s.gap
  rwa [(countdown s).1,(countdown s).2] at a

theorem Engine.cycle (h : Engine x r n s) (e : s.gap=0) :
    let j := free s.slots
    let t := 46*2^j
    let a : State := ⟨s.slots+2^j,0⟩
    Engine (Rule30.run x t) (r+t) n a ∧
    a.u n=s.u n+j ∧ a.v n=s.v n+j ∧
    (∀ i,a.slots.testBit i=(if i=j then true else s.slots.testBit i)) ∧ j<free a.slots := by
  have g := h.step.complete
  dsimp only at g ⊢
  obtain ⟨a,b,u,_⟩ := h.valid.issue e
  have pos := Nat.two_pow_pos (free s.slots)
  rw [a,b,←run_add,Nat.add_assoc,show s.ticks=46 by simp [State.ticks,State.blocks,e],
    show 46+46*(2^free s.slots-1)=46*2^free s.slots by omega] at g
  rw [State.u,a] at u
  refine ⟨g,u,?_,allocated s.slots,farther _⟩
  simp only [State.v,State.u,e,Nat.sub_zero]
  exact u

theorem Engine.unbounded (h : Engine x r n s) (k : Nat) :
    ∃ t q,46*k≤t ∧ s.u n+k≤q.u n ∧ q.gap=0 ∧ k<free q.slots ∧
      Engine (Rule30.run x t) (r+t) n q := by
  induction k with
  | zero =>
    have a := h.complete
    exact ⟨_,_,by omega,by simp [State.u],rfl,a.valid.limit,a⟩
  | succ k ih =>
    obtain ⟨t,q,u,v,d,j,a⟩ := ih
    obtain ⟨b,e,_,_,i⟩ := a.cycle d
    rw [←run_add,Nat.add_assoc] at b
    have p := Nat.two_pow_pos (free q.slots)
    exact ⟨_,_,by omega,by omega,rfl,by omega,b⟩

theorem Engine.large (h : Engine x r n s) (k : Nat) :
    ∃ t q,46*k<t ∧ k≤q.v n ∧ k<q.gap ∧ Engine (Rule30.run x t) (r+t) n q := by
  obtain ⟨t,q,u,v,d,j,a⟩ := h.unbounded k
  have b := a.step
  rw [←run_add,Nat.add_assoc] at b
  have g := (a.valid.issue d)
  have p := a.valid.identity.1
  have e : q.ticks=46 := by simp [State.ticks,State.blocks,d]
  exact ⟨_,_,by omega,by omega,by omega,b⟩

theorem Engine.update (h : Engine x r n s) {k : Nat} (a : room r n s k) :
    let (u,v,w) := decode x k
    let z := x (27+↑r)
    let y := Rule30.run x (read x k).ticks
    let (u',v',w') := decode y (k+(read x k).ticks)
    z=decide (u=v) ∧
    (if z then u'=u+free w ∧ v'=v ∧ w'=w+2^free w
     else u'=u ∧ v'=v+1 ∧ w'=w) ∧
    y (27+↑r+↑(read x k).ticks)=decide (u'=v') := by
  have z := h.flag.trans h.valid.identity.2
  have b := h.step.flag.trans h.step.valid.identity.2
  rw [shift,Int.natCast_add,←Int.add_assoc] at b
  rw [(h.parsed a).1,(h.parsed a).2]
  dsimp only
  rw [(h.step.parsed (h.space a)).2]
  rw [shift] at z
  dsimp only
  refine ⟨z,?_,b⟩
  rw [z,←h.valid.identity.2,State.zero]
  by_cases e : s.gap=0
  · rw [decide_eq_true e,if_pos rfl]
    obtain ⟨i,_,u,v⟩ := h.valid.issue e
    exact ⟨u,v,i⟩
  rw [decide_eq_false e,if_neg (by decide)]
  obtain ⟨i,_,u,v⟩ := h.valid.waiting (by omega)
  exact ⟨u,v,i⟩

end Rule30.HeadSlots
