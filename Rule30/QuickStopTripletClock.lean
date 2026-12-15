import Rule30.QuickStopTriplet

/-! The eleven-tick return is a full-row equality whenever the six-cell entrance passes. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet

def Ready (x : Row) := Armed x ∧ hit x=false
def check (z : Nat) := z%64==14 && !test ((z >>> 6)%32)
def call (z : Nat) := test ((z >>> 6)%32)
def Done (x : Row) := Ready x ∧ tape x=[] ∧ hit (run x 11)=true

variable {x : Row} {t z : Nat}

theorem seen (z : Nat) : hit (seedRow z)=call z := by
  have g : word (seedRow z)=(z >>> 6)%32 := by
    apply Twenty.equal_mod (n:=5)
    intro i l
    have e := Free.bit (seedRow z) l
    unfold word at e
    rw [←Agree.truncate _ _ _ l] at e
    rw [e,Nat.testBit_shiftRight,
      show (7:Int)+↑i=1+↑(6+i:Nat) by omega,east z 11 _ (by omega)]
  rw [hit,g,call]

theorem ready (h : check z=true) : Ready (seedRow z) := by
  have q : z%64=14 ∧ call z=false := by
    simpa only [check,call,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] using h
  refine ⟨⟨Decade.west _ _,?_⟩,by rw [seen,q.2]⟩
  exact ((east z 6).equal (d:=6) (by decide) (by decide)).trans q.1

private theorem column : ∀ t : Fin 11, ∀ j : Fin (layer false t.val).size,
    1≤(layer false t.val).width ∧
      ((layer false t.val).get j.val).testBit 0=(0x7c3:Nat).testBit t.val := by
  decide +kernel

theorem Ready.clock (h : Ready x) (u : t<11) :
    run x t 0=(0x7c3:Nat).testBit t := by
  have v := round h.1 (t:=t) (by rw [h.2];exact Nat.le_of_lt u)
  rw [h.2] at v
  obtain ⟨j,m⟩ := v.2
  obtain ⟨w,q⟩ := column ⟨t,u⟩ j
  change 1≤(layer false t).width at w
  rw [←m,←Agree.truncate _ _ 0 w,low_bit _ (by decide)] at q
  exact q

theorem Ready.marker (h : Ready x) (u : t<11) : mark (run x t) ↔ t=0 := by
  have phase : ∀ t : Fin 11,
      ((field t.val 2).1=false ∧ (field t.val 1).1=false ∧
       (0x7c3:Nat).testBit t.val=true ↔ t.val=0) := by decide +kernel
  have v := round h.1 (t:=t) (by rw [h.2];exact Nat.le_of_lt u)
  have f : run x t (-2)=(field t 2).1 := v.1 1
  have g : run x t (-1)=(field t 1).1 := v.1 0
  rw [mark,f,g,h.clock u]
  exact phase ⟨_,u⟩

theorem replay (h : check z=true) : run (seedRow z) 11=seedRow (advance z) := by
  have a := ready h
  funext i
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [(a.1.reset a.2).1 j,seedRow,Decade.west]
  have g (t : Nat) (v : t≤11) (n : Nat) :
      Upper (run (seedRow z) t) n (forward z t) := by
    induction t generalizing n with
    | zero => exact east _ _
    | succ t ih =>
      have b := (ih (by omega) (n+1)).step
      rw [a.clock v] at b
      exact b
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  exact (g 11 (by decide) (j+1) j (by omega)).trans (east _ (j+1) j (by omega)).symm

end Rule30.Quick.Stop.Free.Port.Triplet
