import Rule30.PentaTollSwiftBootSoloPhaseTest

/-! The transfer queue at zero already contains its own next
command. The zero report and the following four-symbol prefix
restart the transfer with two new high symbols on each side.
No change to the western program or initial row is required. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
open Down (q zero)
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def front : List Bool := [false,true,true,false]
def bridge (b : Nat) := front++Down.word (b+2)
def report (x : Row) (j n : Nat) :=
  alarm x j=true ∧ ∀i,0<i → i<n → alarm x (j+i)=false

variable {x : Row} {j b : Nat}

theorem firstHalf (h : Live x) (t : q x j=false) (f : Starts x j 0 b) :
    pulses x j (width 0 b)=bridge b := by
  have m := (Down.empty _ _).mp f.1
  have r : q x (j+2)=false := by rw [Down.next,f.2.1]
  rw [show width 0 b=2+(b+2) by unfold width;omega,append,shift h f.2.2 r,
    pulses,pulses,pulses,h.output,h.output,m,t,Down.next,m,f.2.1,bridge,
    Down.cons (b+1),Down.cons b]
  rfl

theorem signal (h : Live x) (t : q x j=false) (f : Starts x j 0 b) :
    report x j (width 0 b) := by
  have m := (Down.empty _ _).mp f.1
  constructor
  · rw [alarm,(h.1 j).2.2,t,m,f.contact h]
    rfl
  intro i l u
  unfold width at u
  unfold alarm
  by_cases e : i=1
  · rw [show j+i+1=j+(0+2)+0 by omega,quiet h f.2.2 0 (by omega)]
    exact Bool.and_false _
  rw [show j+i=j+(0+2)+(i-2) by omega,quiet h f.2.2 _ (by omega)]
  rfl

theorem middle (h : Live x) (t : q x j=false) (v : Valid x j (word 0 b) (width 0 b)) :
    q x (j+width 0 b)=false ∧ report x j (width 0 b) ∧
      pending x j (word 0 b) (width 0 b)=bridge b := by
  have g := block x j (word 0 b) []
  rw [List.append_nil,List.nil_append,size,terms] at g
  have f := g.1.mp v
  exact ⟨f.reset,signal h t f,g.2.trans (firstHalf h t f)⟩

theorem lastHalf (h : Live x) (t : q x j=false) (v : Valid x j (bridge b) 4) :
    q x (j+4)=false ∧ (∀i,i<4 → alarm x (j+i)=false) ∧
      pending x j (bridge b) 4=word (b+2) 2 := by
  have g := block x j front (Down.word (b+2))
  have e := g.1.mp v
  simp only [front,List.length_cons,List.length_nil,segment,List.cons.injEq,and_true] at e
  obtain ⟨m,n,r,s⟩ := e
  refine ⟨?_,?_,?_⟩
  · rw [Down.next]
    exact s
  · intro i l
    have u (i : Nat) (p : seen x i=true) : zero x i=false := by
      rw [(h.1 _).2.2,p];simp
    have a := u _ n
    have z := u _ r
    have k : zero x (j+3)=false := by rw [(h.1 _).2.2,Down.next,r];rfl
    rw [alarm]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · rw [Nat.add_zero,a];exact Bool.and_false _
    · rw [a];rfl
    · rw [z];rfl
    rw [k];rfl
  refine g.2.trans ?_
  change Down.word (b+2) ++ pulses x j 4=_
  rw [pulses,pulses,pulses,pulses,pulses,h.output,h.output,h.output,h.output,
    Down.next,Down.next,Down.next,m,n,r,s,t]
  rfl

theorem turnaround (h : Live x) (t : q x j=false) (v : Valid x j (word 0 b) (b+8)) :
    q x (j+(b+8))=false ∧ report x j (b+8) ∧
      pending x j (word 0 b) (b+8)=word (b+2) 2 := by
  rw [show b+8=width 0 b+4 by unfold width;omega,split] at v
  obtain ⟨a,r,s⟩ := middle h t v.1
  have g := v.2
  rw [s] at g
  obtain ⟨z,u,p⟩ := lastHalf h a g
  rw [show b+8=width 0 b+4 by unfold width;omega,←Nat.add_assoc,compose,s]
  refine ⟨z,⟨r.1,?_⟩,p⟩
  intro i l m
  by_cases f : i<width 0 b
  · exact r.2 i l f
  rw [show j+i=j+width 0 b+(i-width 0 b) by omega]
  exact u _ (by omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
