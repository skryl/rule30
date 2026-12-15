import Rule30.QuickStopTripwirePulseAccess

/-! At the next singleton either the stop is selected or the
writer completes one additional lap before selecting it. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Pulse

variable {x : Row} {t d : Nat}

private theorem arms (u : ∀j : Nat,move x (-↑j)=rail t j)
    (v : t%11=0) (r : low (move x)%128=29) : Armed x := by
  have f : x 0=true := by
    have e := congrArg (fun z : Nat => z.testBit 0) r
    change (low (move x)%2^7).testBit 0=(29:Nat).testBit 0 at e
    rw [←Agree.truncate _ _ 0 (by decide),location _ (by decide)] at e
    exact e.trans (by decide +kernel)
  refine ⟨?_,?_⟩
  · intro j
    cases j with
    | zero => exact f
    | succ j =>
      have p := u j
      rw [move,rail,field,v] at p
      rw [show -(↑(j+1:Nat):Int)= -↑j-1 by omega]
      exact p
  have h : low (move x)/2%2^6=low x%2^6 := by
    apply Twenty.equal_mod (n:=6)
    intro i l
    rw [←Nat.testBit_succ,low_bit _ (by omega),low_bit _ (by omega),move]
    congr 1;omega
  omega

theorem dock (u : At d (duration d) x) (h : d=1 ∨ d=2 ∨ d=3) :
    Armed x ∧ hit x=false ∧ state (pins x)=(if d=2 then .zero else .one) ∧
    (d=3 → target (pins x)=.zero ∨ target (pins x)=.ten) ∧
    (port d (target (pins x))).Holds (low (move x)) := by
  obtain ⟨i,r⟩ := u.2
  obtain ⟨p,b,g,s,l,w,e,q⟩ := bridge d h i
  have v := p.1
  have k := exactPins x p r
  refine ⟨arms u.1 (by unfold duration;split <;> decide) ?_,
    (exactGate _ (by omega) r).trans g,k.1.trans s,?_,?_⟩
  · rw [←r,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 7≤(frame d (duration d)).width))] at b
    exact b
  · rw [k.2];exact l
  rw [k.2]
  exact ⟨⟨_,e⟩,by rw [w,q];exact r⟩

def Departure (x : Row) :=
  Armed x ∧ hit x=false ∧ state (pins x)=.one ∧
    ((select (pins x)=.zero ∧ Displays (run x 11) .zero) ∨
     (select (pins x)=.ten ∧ Displays (run x 11) .ten) ∨
     (select (pins x)=.eleven ∧ state (pins (run x 11))=.eleven ∧
       hit (run x 11)=false ∧ Displays (run x 22) .one ∧
       (select (pins (run x 22))=.zero ∨ select (pins (run x 22))=.ten)))

theorem depart (u : At 1 22 x) : Departure x := by
  obtain ⟨a,r,p,_,h⟩ := dock u (Or.inl rfl)
  change state (pins x)=.one at p
  rw [target,p,advance] at h
  have w : ∀i : Nat,move x (-↑i)=rail 0 i := u.1
  refine ⟨a,r,p,?_⟩
  have c : select (pins x)=.zero ∨ select (pins x)=.ten ∨ select (pins x)=.eleven := by
    unfold select
    split
    · exact Or.inl rfl
    split <;> simp
  rcases c with e|e|e
  · rw [e] at h
    have z : At 2 0 x := ⟨w,h⟩
    obtain ⟨l,_,s,_,j⟩ := dock (d:=2) (flow z (by decide) (k:=11) (by decide))
      (Or.inr (Or.inl rfl))
    exact Or.inl ⟨e,⟨l,_,j⟩,s⟩
  · rw [e] at h
    have o : Displays x .one := ⟨⟨a,.ten,h⟩,p⟩
    have q : advance .one (pins x)=.ten := e
    have m := o.next (by rw [q];decide)
    rw [q] at m
    exact Or.inr (Or.inl ⟨e,m⟩)
  rw [e] at h
  have z : At 3 0 x := ⟨w,h⟩
  obtain ⟨i,k⟩ := (flow z (by decide) (k:=11) (by decide)).2
  obtain ⟨b,s,g⟩ := middle i
  have v := b.1
  obtain ⟨l,_,m,q,j⟩ := dock (d:=3) (flow z (by decide) (k:=22) (by decide))
    (Or.inr (Or.inr rfl))
  have y := q rfl
  rw [target,m] at y
  exact Or.inr (Or.inr ⟨e,(exactPins _ b k).1.trans s,
    (exactGate _ (by decide) k).trans g,⟨⟨l,_,j⟩,m⟩,y⟩)

end Rule30.Quick.Stop.Free.Tripwire.Pulse
