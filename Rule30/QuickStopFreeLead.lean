import Rule30.QuickStopFreeLeadPair

/-! The easternmost cell of the twenty-cell entrance
is itself an oscillator. Its first deviation leads the
unique site 3 report by either 27 or 35 ticks. -/
namespace Rule30.Quick.Stop.Free.Port.Lead

def rhythm (t : Nat) := ((0xd8:Nat).testBit (t%11),(0x66f:Nat).testBit (t%11))
def endAt (d : Nat) := if d=0 then 11 else if d=2 then 5 else 8
def date (x : Row) (k : Nat) := 11*k+endAt (choice x k)

variable {x : Row} {k t : Nat}

private theorem table : ∀ d : Fin 4,d.val=0 ∨ d.val=2 ∨ d.val=3 →
    ∀ t : Fin 11,t.val≤endAt d.val → ∀ i : Fin (stage d.val t.val).size,
      let b := stage d.val t.val
      21≤b.width ∧
      ((b.get i.val).testBit 19,(b.get i.val).testBit 20)=
        (if t.val=endAt d.val then ((rhythm t.val).1,!(rhythm t.val).2) else rhythm t.val) := by
  decide +kernel

theorem sense (a : Primed x) (m : t<11) (l : t≤endAt (delay x)) :
    pair (run x t) 19=
      (if t=endAt (delay x) then ((rhythm t).1,!(rhythm t).2) else rhythm t) := by
  have b := cases_delay x
  obtain ⟨i,u⟩ := (a.stages (t:=t) (by unfold duration;omega)).2
  obtain ⟨s,e⟩ := table ⟨delay x,by omega⟩ b ⟨t,m⟩ l i
  dsimp only at s e
  rw [←u,←Agree.truncate _ _ 19 (by omega),←Agree.truncate _ _ 20 (by omega),
    low_bit _ (by decide),low_bit _ (by decide)] at e
  exact e

theorem through (a : Primed x) (p : ∀ j<k,issued x j=false) (l : t<date x k) :
    pair (run x t) 19=rhythm t := by
  have h : t%11<endAt (choice x (t/11)) := by
    by_cases e : t/11=k
    · rw [e];unfold date at l;omega
    have u : t/11<k := by
      have r : endAt (choice x k)≤11 := by unfold endAt;split;omega;split <;> omega
      unfold date at l;omega
    have q := p _ u
    simp [issued] at q
    rw [q,endAt,if_pos rfl];omega
  have y : t/11≤k := by
    have r : endAt (choice x k)≤11 := by unfold endAt;split;omega;split <;> omega
    unfold date at l;omega
  have v := sense (a.visit (k:=t/11) (fun j e => p _ (by omega))) (t:=t%11)
    (by omega) (Nat.le_of_lt h)
  unfold choice at h
  rw [if_neg (Nat.ne_of_lt h),←run_add,show 11*(t/11)+t%11=t by omega] at v
  simpa only [rhythm,Nat.mod_mod] using v

theorem breakAt (a : Primed x) (g : First (issued x) k) :
    pair (run x (date x k)) 19=((rhythm (date x k)).1,!(rhythm (date x k)).2) := by
  have u : endAt (choice x k)<11 := by
    rw [endAt,if_neg (launch g)];split <;> decide
  have v := sense (a.visit g.2) u (Nat.le_refl _)
  change _=(if endAt (choice x k)=endAt (choice x k) then _ else _) at v
  rw [if_pos rfl,←run_add] at v
  simpa only [date,rhythm,show (11*k+endAt (choice x k))%11=endAt (choice x k)%11 by omega] using v

theorem timing (a : Primed x) (g : First (issued x) k) :
    (choice x k=2 ∧ date x k=11*k+5 ∧ arrival x k=date x k+27) ∨
    (k=0 ∧ choice x k=3 ∧ date x k=8 ∧ arrival x k=43) := by
  have b := launch g
  have c : choice x k=0 ∨ choice x k=2 ∨ choice x k=3 := cases_delay _
  by_cases h : choice x k=2
  · left
    rw [date,arrival,h,endAt]
    simp;omega
  have m : k=0 := by
    by_cases q : k=0
    · exact q
    have v := (Map.later a g.2 (by omega)).2
    split at v <;> omega
  right
  have y : choice x k=3 := by omega
  rw [date,arrival,y,m]
  decide

theorem gap (a : Primed x) (g : First (issued x) k) (l : date x k≤t) :
    ∃ d,d<85 ∧ differs x 19 11 (t+d) := by
  let u := max t (arrival x k)
  obtain ⟨d,m,v⟩ := east (Map.loss a g rfl) 16 u (by unfold u;omega)
  have y : arrival x k≤date x k+35 := by
    have w := timing a g
    omega
  have h : u≤t+35 := by unfold u;omega
  refine ⟨u-t+d,by omega,?_⟩
  rw [←Nat.add_assoc,Nat.add_sub_of_le (show t≤u by unfold u;omega)]
  exact v

end Rule30.Quick.Stop.Free.Port.Lead
