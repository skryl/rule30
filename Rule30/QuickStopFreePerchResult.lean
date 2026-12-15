import Rule30.QuickStopFreePerchWall
import Rule30.QuickStopFreeFreshEdit

/-! A single bit at initialization controls the fourth appearance
of 1010. Three appearances and the entire alignment word agree.
The first site 3 report in the escaping case is at tick 164. -/
namespace Rule30.Quick.Stop.Free.Port.Perch

def seed61 (b : Bool) := 0xfa49d7a5a8e+(if b then 2^60 else 0)
def row (b : Bool) := seedRow (seed61 b)
def earlySeed := 0x77852bec612aa5a8e
def early := seedRow earlySeed

set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

private theorem check :
    (∀ b : Bool,seed61 b%2^20=0xa5a8e ∧ clear (seed61 b) 9=true ∧
      (∀ j : Fin 3,sample (raw (seed61 b) (3+2*j.val))=42) ∧
      sample (raw (seed61 b) 9)=(if b then 42 else 10)) ∧
    clear (seed61 false) 12=true ∧ sample (raw (seed61 false) 12)=125 ∧
    earlySeed%2^20=0xa5a8e ∧ clear earlySeed 11=true ∧ sample (raw earlySeed 11)=125 ∧
    ∀ j : Fin 8,sample (raw earlySeed j.val)=(if j.val%2=0 then 42 else 79) := by
  decide +kernel

theorem one (i : Int) : row false i≠row true i ↔ i=61 := by
  by_cases g : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [row,row,seedRow,seedRow,Decade.west,Decade.west]
    simp;omega
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [row,row,seedRow,seedRow,Decade.east,Decade.east,
    show seed61 true=seed61 false ^^^ 2^60 by decide,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : j=60
  · subst j;decide
  rw [decide_eq_false (by omega),Bool.xor_false]
  simp;omega

theorem ready (b : Bool) : Primed (row b) := init (check.1 b).1

theorem three (b : Bool) :
    Clock (row b) 0 ∧ (∀ j<3,stripe (run (row b) (33+22*j))) ∧
      operand (run (row b) 99)=(if b then 42 else 10) := by
  obtain ⟨_,v,c,g⟩ := check.1 b
  have w {j : Nat} (l : j≤9) := (ready b).prefix (w:=27) (east _ _) (by decide) v l
  refine ⟨?_,?_,(w (j:=9) (by decide)).trans g⟩
  · intro r l
    rw [Nat.zero_add]
    exact (ready b).running ((ready b).path (w:=27) (east _ _) (by decide) v).2.2 (by omega)
  intro j l
  apply stripe_of
  rw [show 33+22*j=11*(3+2*j) by omega,w (by omega)]
  exact c ⟨j,l⟩

theorem settled : Mark (row true) 0 := by
  obtain ⟨q,v,g⟩ := three true
  refine ⟨q,?_⟩
  intro i h
  by_cases s : i<3
  · exact v i s
  rw [show i=3 by omega]
  exact stripe_of g

theorem escape : Fresh.Trigger (row false) 12 :=
  Fresh.trigger (ready false) (east _ _) check.2.1 check.2.2.1

theorem exact_pair (b : Bool) (t : Nat) :
    (Mark (row b) t ↔ b=true ∧ t%22=0) ∧
    (reports (row b) t ↔ b=false ∧ t=164) := by
  cases b with
  | false =>
    have h : ¬Mark (row false) t := by
      intro m
      have s := (m.sound (ready false)).2.2.2.2 12
      exact Bool.false_ne_true (s.symm.trans escape.1.1)
    simpa [h] using escape.2.2.1 t
  | true =>
    have s := (settled.sound (ready true)).2.2.2.2
    have n := (Span.quiet_iff (ready true)).mpr s
    have u : ¬reports (row true) t := fun g => n ⟨_,g⟩
    simpa [u] using settled.later (ready true) (u:=t) (Nat.zero_le _)

theorem initial :
    (∀ j<8,operand (run early (11*j))=(if j%2=0 then 42 else 79)) ∧
      Fresh.Trigger early 11 := by
  obtain ⟨h,v,c,d⟩ := check.2.2.2
  have a := init (z:=earlySeed) h
  refine ⟨?_,Fresh.trigger a (east _ _) v c⟩
  intro j l
  rw [early,a.prefix (w:=27) (east _ _) (by decide) v (by omega)]
  exact d ⟨j,l⟩

end Rule30.Quick.Stop.Free.Port.Perch
