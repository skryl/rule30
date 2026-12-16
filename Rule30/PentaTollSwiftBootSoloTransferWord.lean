import Rule30.PentaTollSwiftBootSoloTransfer

/-! A row of a highs, two lows, b+1 highs and one low represents
the two counters (a,b). The second low is the unique doubled-zero
pulse in a positive round. It restores the lost leading one of the
second counter and inserts a new one. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
open Down (q zero)
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def word (a b : Nat) := Down.word a ++ false::Down.word (b+1)
def width (a b : Nat) := a+b+4
def Starts (x : Row) (j a b : Nat) :=
  Down.Starts x j a ∧ seen x (j+(a+1))=false ∧ Down.Starts x (j+(a+2)) (b+1)
def alarm (x : Row) (j : Nat) := zero x j && zero x (j+1)

theorem size (a b : Nat) : (word a b).length=width a b := by
  simp [word,width,Down.word]
  omega

theorem length (a b : Nat) : width (a+1) b=width a (b+1) := by unfold width;omega

theorem terms (x : Row) (j a b : Nat) :
    segment (seen x) j (width a b)=word a b ↔ Starts x j a b := by
  rw [show width a b=(a+1)+(b+1+1+1) by unfold width;omega,FIFO.merge,
    show segment (seen x) (j+(a+1)) (b+1+1+1)=seen x (j+(a+1))::
      segment (seen x) (j+(a+1)+1) (b+1+1) from rfl,word,show j+(a+1)+1=j+(a+2) by omega]
  have v := FIFO.count (seen x) j (a+1)
  have e : (Down.word a).length=a+1 := by simp [Down.word]
  constructor
  · intro h
    obtain ⟨r,t⟩ := List.append_inj h (v.trans e.symm)
    exact ⟨r,List.cons.inj t⟩
  rintro ⟨r,t,u⟩
  rw [Down.Starts] at r u
  rw [r,t,u]

variable {x : Row} {j a b n : Nat}

theorem silent (h : Live x) (m : Nat) (f : ∀r,r<m → zero x (j+r)=false) :
    pulses x j m=Down.pulses x j m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    have z := f 0 (by omega)
    rw [Nat.add_zero] at z
    rw [pulses,Down.pulses,ih,send,h.2,z]
    · simp
    intro r l
    rw [show j+1+r=j+(r+1) by omega]
    exact f _ (by omega)

theorem quiet (h : Live x) (g : Down.Starts x j (n+1)) (i : Nat) (l : i≤n+1) :
    zero x (j+i)=false := by
  have r := g.report h.1 i l
  simp at r
  exact r

theorem shift (h : Live x) (g : Down.Starts x j (n+1)) (t : q x j=false) :
    pulses x j (n+2)=Down.word n := by
  rw [silent h _ (fun i l=>quiet h g i (by omega))]
  exact g.decrement h.1 t

theorem Starts.reset (g : Starts x j a b) : q x (j+width a b)=false := by
  rw [show j+width a b=j+(a+2)+(b+1+1) by unfold width;omega]
  exact g.2.2.reset

theorem Starts.contact (h : Live x) (g : Starts x j a b) : zero x (j+(a+1))=true := by
  rw [(h.1 _).2.2,g.1.reset,g.2.1]
  rfl

theorem Starts.send (h : Live x) (g : Starts x j (a+1) b) (t : q x j=false) :
    pulses x j (width (a+1) b)=word a (b+1) := by
  have v : q x (j+(a+1+1)+1)=false := by rw [Down.next,g.2.1]
  rw [show j+(a+1+1)+1=j+(a+1+2) by omega] at v
  rw [show width (a+1) b=(a+2)+(b+1+1+1) by unfold width;omega,
    append,shift h g.1 t,pulses,h.output,g.2.1,g.1.reset,
    show j+(a+2)+1=j+(a+1+2) by omega,shift h g.2.2 v,word,Down.cons]
  rfl

theorem Starts.clear (h : Live x) (g : Starts x j (a+1) b) (i : Nat)
    (l : i<width (a+1) b) : alarm x (j+i)=false := by
  unfold width at l
  unfold alarm
  by_cases s : i≤a+1
  · rw [quiet h g.1 i s];rfl
  by_cases z : i=a+2
  · rw [show j+i+1=j+(a+1+2)+0 by omega,quiet h g.2.2 0 (by omega)]
    exact Bool.and_false _
  rw [show j+i=j+(a+1+2)+(i-(a+1+2)) by omega,quiet h g.2.2 _ (by omega)]
  rfl

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
