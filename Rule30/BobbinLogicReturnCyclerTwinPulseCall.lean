import Rule30.BobbinLogicReturnCyclerTwinPulseQueue

/-! The designated commands are actual high bits of the binary
queue. At the first change every one of them calls the selected
appendant. Extra commands between sweeps are unrestricted. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def atTime (x : Word) (t i : Nat) := stamp x (t+2)+5*i+1

def calls (x : Word) (t i : Nat) (d : Digit) : Prop :=
  let b := atTime x t i
  phase b=d ∧ ∃v,line source x b=true::v ∧ line source x (b+1)=v++birth d

def sample (x : Word) (t : Nat) := phase (atTime x t 0)

theorem size (k n : Nat) : (sourceWord k n).length=5*(k+n)+1 := by
  have l (d : Digit) (i : Nat) : (rep [d] i).length=i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [rep,List.length_append,ih];simp [Nat.add_comm]
  rw [sourceWord,Energy.size,List.length_append,front,unit,l,l]
  rfl

theorem frontLength (k : Nat) : (children (front k)).length=5*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (birth 2++children (front k)).length=_
    rw [List.length_append,ih,show (birth 2).length=5 by rfl]
    omega

theorem issued {k i : Nat} (a : i<k) (t m : Nat) :
    calls (sourceWord k (width t*m)) t i (phaseOut t m+1) := by
  let x := sourceWord k (width t*m)
  let s := stamp x (t+2)
  have p : phase s=phaseOut t m ∧ ∃v,line source x s=children (front k)++v := packets k t m
  obtain ⟨v,h⟩ := p.2
  have f : front k=front i++(2::front (k-i-1)) := by
    have u := rep.add [2] i (k-i-1+1)
    rw [show i+(k-i-1+1)=k by omega] at u
    exact u
  rw [f,children,List.flatMap_append,List.flatMap_cons,List.append_assoc] at h
  have j := sweep h
  rw [←children,frontLength] at j
  have e : phase (s+5*i+1)=phaseOut t m+1 := by
    rw [phase.add,←p.1]
    have u : phase (s+5*i)=phase s := Fin.ext (show (s+5*i)%5=s%5 by omega)
    rw [u]
  have b : ∃v,line source x (s+5*i+1)=true::v := by
    rw [HiddenTile.Ivy.Fifo.tick,j]
    exact ⟨_,rfl⟩
  obtain ⟨v,g⟩ := b
  refine ⟨e,v,g,?_⟩
  change line source x (s+5*i+1+1)=_
  rw [HiddenTile.Ivy.Fifo.tick,g,←e]
  rfl

theorem sampled (k t m : Nat) :
    sample (sourceWord k (width t*m)) t=phaseOut t m+1 := by
  rw [sample,atTime,Nat.mul_zero,Nat.add_zero,phase.add,(packets k t m).1]

theorem tracks (k n t : Nat) :
    (∀j<t,sample (sourceWord k n) j=2) ↔ width t ∣ n := by
  induction t with
  | zero => exact iff_of_true (by omega) (Nat.one_dvd _)
  | succ t ih =>
    rw [Nat.forall_lt_succ_right,ih,←test,←test,advance]
    by_cases h : quiet n t
    · obtain ⟨m,rfl⟩ := (test ..).mp h
      rw [sampled,(scaled t m).2,write]
      exact and_congr_right fun _ =>
        (show ∀q : Digit, q+1=2 ↔ q=1 by decide) (phaseOut t m)
    simp only [h,false_and]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
