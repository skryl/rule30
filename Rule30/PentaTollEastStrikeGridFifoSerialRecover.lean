import Rule30.PentaTollEastStrikeGridFifoSerialClock

/-! A conditional appendant and an unconditional pop are injective
when the head is logged. Only two bits per step are needed for
recovery. The remaining slack enforces a uniform growth rate. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 700

theorem undo {op : Op} {w v : Word} (a : w.head?=v.head?) (e : act op w=act op v) : w=v := by
  rcases w with _|⟨b,w⟩ <;> rcases v with _|⟨c,v⟩
  · rfl
  · contradiction
  · contradiction
  have u : b=c := Option.some.inj a
  subst c
  cases op with
  | none => exact congrArg (List.cons b) e
  | some d =>
    change (b::w)++push b d=(b::v)++push b d at e
    exact List.append_cancel_right e

theorem logged {op a b : Op} {h g : Word} (e : trace op a++h=trace op b++g) : a=b ∧ h=g := by
  rw [trace,trace,List.cons_append,List.cons_append,List.cons_append,List.cons_append] at e
  obtain ⟨l,e⟩ := List.cons.inj e
  obtain ⟨u,e⟩ := List.cons.inj e
  have v : a=b := by
    rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> first | rfl | contradiction
  subst b
  exact ⟨rfl,List.append_cancel_left e⟩

namespace Table

variable (p : Table)

theorem previous {q r : Nat} (l : q<p.ops.length) (m : r<p.ops.length)
    (e : p.index (q+1)=p.index (r+1)) : q=r := by
  rw [index,index] at e
  by_cases a : q+1=p.ops.length
  · by_cases b : r+1=p.ops.length
    · omega
    rw [a,Nat.mod_self,Nat.mod_eq_of_lt (show r+1<p.ops.length by omega)] at e
    omega
  rw [Nat.mod_eq_of_lt (show q+1<p.ops.length by omega)] at e
  by_cases b : r+1=p.ops.length
  · rw [b,Nat.mod_self] at e;omega
  rw [Nat.mod_eq_of_lt (show r+1<p.ops.length by omega)] at e
  omega

theorem injective {x y : Word} (a : p.Good x) (b : p.Good y) (e : p.machine.step x=p.machine.step y) :
    x=y := by
  obtain ⟨q,w,h,l,rfl⟩ := a
  obtain ⟨r,v,g,m,rfl⟩ := b
  rw [p.next _ _ _ l,p.next _ _ _ m] at e
  obtain ⟨u,z,d⟩ := unique (Nat.lt_of_lt_of_le (p.lt _) p.fits)
    (Nat.lt_of_lt_of_le (p.lt _) p.fits) e
  have s := p.previous l m u
  subst r
  obtain ⟨i,t⟩ := logged d
  rw [undo i z,t]

theorem distinguish (w u : Word) (k : Nat) :
    iterateSource p.machine.step (p.encode w) k=iterateSource p.machine.step (p.encode u) k ↔
      w=u := by
  constructor
  · intro e
    induction k with
    | zero => exact (unique (Nat.lt_of_lt_of_le p.positive p.fits)
        (Nat.lt_of_lt_of_le p.positive p.fits) e).2.1
    | succ k ih =>
      rw [Tag.add,Tag.add _ (p.encode u),iterateSource,iterateSource,iterateSource,iterateSource] at e
      exact ih (p.injective (p.run w k).1 (p.run u k).1 e)
  intro e;rw [e]

end Table
end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
