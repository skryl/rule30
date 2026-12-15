import Rule30.QuickStopTripwireCheck

/-! A row can be checked using a bounded prefix. The transfer
theorem propagates the check through eleven ordinary steps. -/
namespace Rule30.Quick.Stop.Free.Tripwire

def Open (x : Row) := Armed x ∧ ∃s,(start s).Holds (low (move x))

def Displays (x : Row) (s : Slot) := Open x ∧ state (pins x)=s

def Board (x : Row) :=
  (∀i : Nat,x (-↑i)=(field 0 i).1) ∧ low x%2^31=0x2432328e

variable {x : Row} {s : Slot}

theorem Board.armed (a : Board x) : Armed x := ⟨a.1,by have := a.2;omega⟩

theorem Board.starts (a : Board x) :
    Displays x .one ∧ select (pins x)=.eleven := by
  have e : low (move x)%2^32=2*0x2432328e+1 := by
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
  obtain ⟨w,i,u,z⟩ := input
  rw [←w,←u] at e
  have b := source .eleven ⟨initial,i⟩
  have h := exactPins x b.1 e
  have k := h.1.trans z
  have y := h.2.trans b.2.2
  rw [target,k] at y
  exact ⟨⟨⟨a.armed,.eleven,⟨initial,i⟩,e⟩,k⟩,y⟩

private theorem restore (t : Nat) : Decade.pull (rail (t+1)) (field t 1)=rail t := by
  have g (i : Nat) : Decade.pairs (rail (t+1)) (field t 1) i=field t (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Decade.pairs,ih,backward t (i+1)];rfl
  funext i
  exact congrArg Prod.fst (g i)

theorem Open.wait (a : Open x) : hit x=false := by
  obtain ⟨s,i,e⟩ := a.2
  obtain ⟨⟨v,_⟩,h,_⟩ := source s i
  exact (exactGate x (by omega) e).trans h

theorem Open.start (a : Open x) :
    Ready (rail 0) (Tripwire.start (target (pins x))) (move x) := by
  obtain ⟨s,i,e⟩ := a.2
  obtain ⟨v,_,g⟩ := source s i
  rw [(exactPins x v e).2,g]
  refine ⟨?_,i,e⟩
  intro i
  unfold move rail
  rw [show -(i:Int)-1= -↑(i+1:Nat) by omega,a.1.1]

theorem Open.cycle (a : Open x) {t : Nat} (l : t≤11) :
    Ready (rail t) (stage (target (pins x)).number t) (move (run x t)) := by
  induction t with
  | zero => exact a.start
  | succ t ih =>
    have g := ih (by omega)
    rw [←restore] at g
    have h := route (target (pins x)) ⟨t,l⟩
    have e : move (run x (t+1))=step (move (run x t)) := by
      funext i
      simp only [move,run,step,show i-1+1=i+1-1 by omega]
    rw [e]
    exact g.tick h.1 h.2

theorem Open.next (a : Open x) (p : target (pins x)≠.alarm) :
    Displays (run x 11) (target (pins x)) := by
  obtain ⟨i,e⟩ := (a.cycle (t:=11) (by decide)).2
  have h := (arrival (target (pins x)) i).2
  rw [if_neg p] at h
  obtain ⟨g,r,w,j,k⟩ := h
  refine ⟨⟨a.1.reset a.wait,_,⟨_,j⟩,?_⟩,(exactPins _ g e).1.trans r⟩
  rw [←w,k];exact e

theorem Open.signal (a : Open x) (p : target (pins x)=.alarm) :
    hit (run x 11)=true := by
  obtain ⟨i,e⟩ := (a.cycle (t:=11) (by decide)).2
  obtain ⟨g,h⟩ := arrival (target (pins x)) i
  rw [if_pos p] at h
  exact (exactGate _ g e).trans h

theorem Displays.next (a : Displays x s) (p : advance s (pins x)≠.alarm) :
    Displays (run x 11) (advance s (pins x)) := by
  have e : target (pins x)=advance s (pins x) := by rw [target,a.2]
  rw [←e]
  exact a.1.next (e ▸ p)

end Rule30.Quick.Stop.Free.Tripwire
