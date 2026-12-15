import Rule30.QuickStopTripwireDates

/-! Both interfaces are on the actual orbit. The comparison
boards differ there only on the three data sites or the relay bit. -/
namespace Rule30.Quick.Stop.Free.Tripwire
open Port (seedRow)

set_option maxRecDepth 19000

variable {z j : Nat} {x : Row}

theorem upper (z : Nat) : Full (seedRow z) z := fun _ => Decade.east _ _ _

theorem board (h : z%2^31=0x2432328e) : Board (seedRow z) :=
  ⟨Decade.west _ _,((upper z).lowEq (by decide)).trans h⟩

theorem Full.equal (g : Full x z) (a : Board x) : x=seedRow z := by
  funext i
  by_cases v : i≤0
  · obtain ⟨n,rfl⟩ : ∃n : Nat,i= -↑n := ⟨(-i).toNat,by omega⟩
    rw [a.1,seedRow,Decade.west]
  obtain ⟨n,rfl⟩ : ∃n : Nat,i=1+↑n := ⟨(i-1).toNat,by omega⟩
  rw [g,seedRow,Decade.east]

theorem reach (h : z%2^31=0x2432328e) (p : check j z=true)
    (d : east z j%2^31=0x2432328e) :
    (∀i<j,stop (seedRow z) i=false) ∧ run (seedRow z) (22*j)=seedRow (east z j) := by
  obtain ⟨q,a,r⟩ := checkedBoard (board h) (upper z) p d
  rw [show 22*j=11*(2*j) by omega]
  exact ⟨q,r.equal a⟩

def entry := seedRow origin
def firstCopy (w : Data) := seedRow (incoming w)
def lastCopy (w : Data) (b : Bool) := seedRow (force w b)

theorem startRow :
    (∀i<7,stop entry i=false) ∧ run entry 154=seedRow delivered :=
  reach deliveredCheck.1 deliveredCheck.2.1 deliveredCheck.2.2.1

theorem middleRow (w : Data) :
    (∀i<25,stop (firstCopy w) i=false) ∧
    run (firstCopy w) 550=seedRow (switch w) :=
  reach (switchCheck w).1 (switchCheck w).2.1 (switchCheck w).2.2.1

theorem lastRow (w : Data) (b : Bool) :
    First (stop (lastCopy w b)) (laps b) ∧ choice (lastCopy w b) (laps b)=.ten ∧
    loss (lastCopy w b) (laps b)=22*laps b+54 :=
  checkedStop (board (forceCheck w b).1) (upper _) (forceCheck w b).2.1 (forceCheck w b).2.2

theorem replace (z i : Nat) (b : Bool) (r : Int) :
    seedRow (set z i b) r=if r=1+↑i then b else seedRow z r := by
  by_cases a : r≤0
  · obtain ⟨n,rfl⟩ : ∃n : Nat,r= -↑n := ⟨(-r).toNat,by omega⟩
    rw [if_neg (by omega),seedRow,seedRow,Decade.west,Decade.west]
  obtain ⟨n,rfl⟩ : ∃n : Nat,r=1+↑n := ⟨(r-1).toNat,by omega⟩
  rw [seedRow,seedRow,Decade.east,Decade.east,set]
  by_cases l : n=i
  · subst n
    rw [if_pos rfl]
    split
    · assumption
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_true rfl,Bool.xor_true]
    cases b <;> simp_all
  rw [if_neg (show ¬(1:Int)+↑n=1+↑i by omega)]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]

theorem assignment (w : Data) (r : Int) :
    firstCopy w r=if r=219 then w.2.2 else if r=220 then w.2.1 else
      if r=224 then w.1 else run entry 154 r := by
  rw [firstCopy,incoming,insert,replace,replace,replace,startRow.2];rfl

theorem pin (w : Data) (b : Bool) (r : Int) :
    lastCopy w b r=if r=63 then b else run (firstCopy w) 550 r := by
  rw [lastCopy,force,replace,(middleRow w).2];rfl

theorem data :
    (run entry 154 224,run entry 154 220,run entry 154 219)=key := by
  rw [startRow.2]
  rw [←show contents delivered=key from deliveredCheck.2.2.2]
  rw [contents,Prod.mk.injEq,Prod.mk.injEq]
  exact ⟨upper _ 223,upper _ 219,upper _ 218⟩

theorem control (w : Data) : run (firstCopy w) 550 63=decide (w=key) := by
  rw [(middleRow w).2]
  exact (upper _ 62).trans (switchCheck w).2.2.2

theorem unchanged : firstCopy key=run entry 154 := by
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

theorem direct (w : Data) : lastCopy w (decide (w=key))=run (firstCopy w) 550 := by
  funext i
  rw [pin]
  split
  · subst i;exact (control _).symm
  rfl

end Rule30.Quick.Stop.Free.Tripwire
