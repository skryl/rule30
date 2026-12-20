import Rule30.BobbinLogicReturnOdometerCut

/-! A single transcript of the unmodified five binary rules issues
the low digit and then its programmed image at generated highs.
The input n can be arbitrarily large. Neither controller depends on n. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer.Cut
open HiddenTile.Ivy.Fifo (Word line table tick)
set_option Elab.async false

def input (f : Digit → Digit) (n : Nat) := Energy.literal 0 (initial f n)

theorem ready (f : Digit → Digit) (n : Nat) :
    read (input f n) (stamp (input f n) 29)=result f (n/5) (phase n) := by
  rw [Fifo.exact,input,Energy.install,execute]

def Issued (w : Word) (t : Nat) (d : Digit) :=
  phase t=d ∧ ∃v,line source w t=true::v ∧ line source w (t+1)=v++birth d

theorem emit {w v : Word} {t : Nat} {d : Digit}
    (h : line source w t=true::v) (e : phase t=d) : Issued w t d := by
  refine ⟨e,v,h,?_⟩
  have g : table source t=birth d := congrArg birth e
  rw [tick,h,g];rfl

theorem first (f : Digit → Digit) (n : Nat) :
    Issued (input f n) (stamp (input f n) 30) (q (phase n)) := by
  have e : phase (stamp (input f n) 30)=q (phase n) := by
    rw [stamp,←scan.write,←read,ready];rfl
  have v : ∃v,line source (input f n) (stamp (input f n) 30)=true::v := by
    rw [stamp,produced,ready,result]
    exact ⟨_,rfl⟩
  obtain ⟨_,v⟩ := v
  exact emit v e

theorem lead (i : Digit) :
    skip i≤2 ∧ ∃v,children (send i [0,1]).ones=List.replicate (skip i) false++true::v := by
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert
  rcases a with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,_,rfl⟩

theorem prefixAt (f : Digit → Digit) (n : Nat) :
    ∃v,line source (input f n) (stamp (input f n) 31)=
      List.replicate (skip (q (phase n))) false++true::v := by
  obtain ⟨v,e⟩ := (lead (q (phase n))).2
  have g : read (input f n) (stamp (input f n) 30)=turn (result f (n/5) (phase n)) := by
    rw [stamp,generation,ready]
  rw [stamp,produced,g,turn,result,send.append,pre]
  rw [children,List.flatMap_append,←children,e,List.append_assoc]
  exact ⟨_,rfl⟩

theorem drop {w v : Word} {n t : Nat}
    (h : line source w t=List.replicate n false++true::v) :
    line source w (t+n)=true::v := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    rw [show t+(n+1)=t+1+n by omega]
    apply ih
    rw [tick,h,List.replicate_succ];rfl

theorem phasePlus (t n : Nat) : phase (t+n)=phase t+phase n := by
  induction n with
  | zero => exact (show ∀x : Digit,x=x+phase 0 by decide) _
  | succ n ih =>
    rw [←Nat.add_assoc,phase.add,ih,phase.add]
    exact (show ∀a b : Digit,a+b+1=a+(b+1) by decide) _ _

theorem second (f : Digit → Digit) (n : Nat) :
    Issued (input f n) (stamp (input f n) 31+skip (q (phase n))) (f (phase n)) := by
  obtain ⟨_,e⟩ := prefixAt f n
  apply emit (drop e)
  rw [phasePlus,stamp,←scan.write,←read,stamp,generation,ready]
  exact address _ _ _

theorem literal (f : Digit → Digit) (n : Nat) :
    let w := input f n
    let d := phase n
    Issued w (stamp w 30) (q d) ∧
      ∃k≤2,Issued w (stamp w 31+k) (f d) :=
  ⟨first _ _,_,(lead _).1,second _ _⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer.Cut
