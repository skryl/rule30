import Rule30.BobbinRelayRailTwinRun

/-!
Interpret the two moving reference points as zero. The semantic
hypothesis excludes underflow, it does not decide the instruction.
The literal row contains the instruction stream at initialization.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev Reg := Nat × Nat

def executes (op : Code) (s t : Reg) : Prop :=
  match op.val with
  | 0 => s=(t.1+1,t.2)
  | 1 => t=(s.1+1,s.2)
  | 2 => t=s
  | 3 => s=(t.1,t.2+1)
  | _ => t=(s.1,s.2+1)

def Legal (f : Program) (v : Nat → Reg) :=
  v 0=(0,0) ∧ ∀j, executes (f j) (v j) (v (j+1))

theorem account {s t : Reg} {op : Code} (h : executes op s t) :
    s.1+alpha op=t.1+118 ∧ s.2+delta op=t.2+21 := by
  have a : ∀i : Code,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases s with ⟨p,q⟩
  rcases t with ⟨r,b⟩
  rcases a op with rfl|rfl|rfl|rfl|rfl <;>
    simp [executes,alpha,delta] at * <;> omega

variable {f : Program} {v : Nat → Reg}

theorem totals (h : Legal f v) (j : Nat) :
    total alpha f j=118*j+(v j).1 ∧ total delta f j=21*j+(v j).2 := by
  induction j with
  | zero => rw [h.1];exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [total,total,ih.1,ih.2]
    have e := account (h.2 j)
    omega

def late (j : Nat) := date (ray j+1) (15*(21*j+1)+1)

/-- Two one-cell zero tests on the same orbit. The first sample is
low for zero. The second has the opposite polarity. -/
theorem zeros (h : Legal f v) (j : Nat) :
    run (row (seed f)) (1770*j) (-25-849*(j:Int))=((v j).1 != 0) ∧
    run (row (seed f)) (late j) (↑(late j)-↑(ray j))=((v j).2 == 0) := by
  obtain ⟨a,b⟩ := totals h j
  obtain ⟨p,q,_⟩ := measured f j (118*j) (21*j) (by omega) (by omega)
  have e : (118*j != total alpha f j)=((v j).1 != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,beq_iff_eq];omega
  have m : (21*j == total delta f j)=((v j).2 == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,beq_iff_eq];omega
  rw [show 15*(118*j)=1770*j by omega,e] at p
  rw [m] at q
  simp only [atTime,Cascade.frame,Int.zero_add] at p q
  rw [show (↑(1770*j : Nat):Int)-↑(ray j)= -25-849*(j:Int) by unfold ray;omega] at p
  exact ⟨p,q⟩

theorem patch {g : Program} {k : Nat} (h : ∀ j≥k,f j=g j)
    (i : Nat) (hi : 26+2619*k≤i) : seed f i=seed g i := by
  simp only [seed,start,Rec.concat,if_neg (show ¬i<26 by omega),load,h ((i-26)/2619) (by omega)]

theorem period {k p : Nat} (h : ∀ j≥k,f (j+p)=f j)
    (i : Nat) (hi : 26+2619*k≤i) : seed f (i+2619*p)=seed f i := by
  rw [seed,start,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),load,load,
    show (i+2619*p-26)/2619=(i-26)/2619+p by omega,
    show (i+2619*p-26)%2619=(i-26)%2619 by omega,h _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
