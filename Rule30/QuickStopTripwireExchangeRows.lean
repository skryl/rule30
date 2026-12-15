import Rule30.QuickStopTripwireExchangeMatch

/-! Assignment of the source sites and of the three sites
across which the pulse and quiet histories differ. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Exchange
open Port (seedRow)

set_option maxRecDepth 21000

def machine := seedRow seed
def base (w : Data) := seedRow (applied w)
def launch (w : Data) (b : Bool) := seedRow (gateRow w b)

theorem startRow :
    (∀i<7,stop machine i=false) ∧ run machine 154=seedRow dataRow :=
  reach baseCheck.1 baseCheck.2.1 baseCheck.2.2.1

private theorem equality {x : Row} {z : Nat} (g : Full x z) (a : Armed x) :
    x=seedRow z := by
  funext i
  by_cases v : i≤0
  · obtain ⟨n,rfl⟩ : ∃n : Nat,i= -↑n := ⟨(-i).toNat,by omega⟩
    rw [a.1,seedRow,Decade.west]
  obtain ⟨n,rfl⟩ : ∃n : Nat,i=1+↑n := ⟨(i-1).toNat,by omega⟩
  rw [g,seedRow,Decade.east]

theorem middleRow (w : Data) :
    (∀i<28,stop (base w) i=false) ∧
    run (base w) 616=seedRow (arrived w) := by
  obtain ⟨q,h,r⟩ := checked (board (dataCheck w).1).starts.1 (upper _) (dataCheck w).2.1
  exact ⟨q,equality r h.1.1⟩

theorem assignment (w : Data) (r : Int) :
    base w r=if r=219 then w.2.2 else if r=220 then w.2.1 else
      if r=224 then w.1 else run machine 154 r := by
  rw [base,applied,insert,replace,replace,replace,startRow.2];rfl

theorem pin (w : Data) (b : Bool) (r : Int) :
    launch w b r=if r=31 then b else if r=30 then !b else if r=29 then b
    else run (base w) 616 r := by
  rw [launch,gateRow,impose,replace,replace,replace,(middleRow w).2];rfl

theorem data :
    (run machine 154 224,run machine 154 220,run machine 154 219)=key := by
  rw [startRow.2]
  rw [←show contents dataRow=key from baseCheck.2.2.2]
  rw [contents,Prod.mk.injEq,Prod.mk.injEq]
  exact ⟨upper _ 223,upper _ 219,upper _ 218⟩

theorem unchanged : base key=run machine 154 := by
  funext i
  rw [assignment]
  have h := data
  change (_,_,_)=(_,_,_) at h
  simp only [Prod.mk.injEq] at h
  split
  · subst i;exact h.2.2.symm
  split
  · subst i;exact h.2.1.symm
  split
  · subst i;exact h.1.symm
  rfl

theorem direct (w : Data) : launch w (early w)=run (base w) 616 := by
  rw [launch,(dataCheck w).2.2.2,(middleRow w).2]

private theorem raised {x : Row}
    (a : (∀i : Nat,x (-↑i)=(field 0 i).1) ∧ low x%2^31=0x5432328e) :
    Displays x .one ∧ select (pins x)=.eleven := by
  have e : low (move x)%2^32=2*0x5432328e+1 := by
    have f : low (move x)/2%2^31=low x%2^31 := by
      apply Twenty.equal_mod (n:=31)
      intro i h
      rw [←Nat.testBit_succ,low_bit _ (by omega),low_bit _ (by omega),move]
      congr 1;omega
    have b : (low (move x)).testBit 0=true := (low_bit _ (i:=0) (by decide)).trans (a.1 0)
    rw [Nat.testBit_zero] at b
    rw [a.2] at f
    simp at b
    omega
  have input2 : (start .eleven).width=32 ∧ 16<(start .eleven).size ∧
      (start .eleven).get 16=2*0x5432328e+1 ∧
      state (bits ((start .eleven).get 16))=.one := by decide +kernel
  obtain ⟨w,i,u,z⟩ := input2
  rw [←w,←u] at e
  have b := source .eleven ⟨16,i⟩
  have h := exactPins x b.1 e
  have k := h.1.trans z
  have y := h.2.trans b.2.2
  rw [target,k] at y
  exact ⟨⟨⟨⟨a.1,by have := a.2;omega⟩,.eleven,⟨16,i⟩,e⟩,k⟩,y⟩


theorem opens (w : Data) (b : Bool) : Displays (launch w b) .one := by
  cases b with
  | false => exact (board (z:=gateRow w false) (gateCheck w false).1).starts.1
  | true => exact (raised ⟨Decade.west _ _,((upper (gateRow w true)).lowEq (by decide)).trans
      (gateCheck w true).1⟩).1

theorem tail (w : Data) (b : Bool) :
    (∀i<gap b,stop (launch w b) i=false) ∧
    Displays (row (launch w b) (2*gap b)) .one ∧ choice (launch w b) (gap b)=.ten := by
  obtain ⟨q,h,r⟩ := checked (opens w b) (upper _) (gateCheck w b).2.1
  exact ⟨q,h,r.selected.trans (gateCheck w b).2.2⟩

end Rule30.Quick.Stop.Free.Tripwire.Exchange
