import Rule30.CompassTurnSignal

/-!
The two logical arms have physical representatives. The first
record is actually toggled. Its corrected new value later controls
the action on the opposite word. The direction of the second action
distinguishes a write of one from a write of zero.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (Words state index)
open Ruler (frame)

theorem scaled {n j : Nat} (h : j=index n) :
    j=index (stretch n) ∧ (state (stretch n)).record j=(state n).record j ∧
      (state (stretch n)).record (j+1)=(state n).record (j+1) := by
  let m := n/2^(j+1)
  have u : stretch n+1=2^j*(2*(9*m+4)+1) := by
    rw [stretch_eq,starts h,Nat.mul_left_comm,show 9*(2*(n/2^(j+1))+1)=2*(9*m+4)+1
      by unfold m;omega]
  have v := (address u).1
  obtain ⟨a,b⟩ := terms v
  obtain ⟨c,d⟩ := terms h
  rw [(HeadContact.split u).2.2.1,show (9*m+4)%2=m%2 by omega] at a b
  rw [(show ∀ k : Nat, (9*k+4)/2%2=k/2%2 by intro k;rw [show (9*k+4)/2=k/2+4*k+2 by omega];omega) m] at b
  exact ⟨v,a.trans c.symm,b.trans d.symm⟩

namespace Panel
variable (q : Panel)

def entry (n : Nat) := q.stream (clock n)
def raw (n j : Nat) := q.entry n (q.receiver j)
def write (n j : Nat) := frame (q.entry n) (q.delayAt j) (q.receiver j)

theorem transport (n j : Nat) :
    ∀ i>q.tag j, q.entry (n+2^j) i=q.rowAt (stretch n+2^j) i := by
  have e : stretch (n+2^j)=stretch n+2^j+2^(j+3)*1 := by
    rw [Nat.pow_add]
    unfold stretch
    omega
  change ∀ i>q.tag j, q.rowAt (stretch (n+2^j)) i=_
  rw [e]
  exact (q.separated (j+3) 1 _).1

theorem launch {n j : Nat} (h : j=index n) :
    q.entry n (q.tap j)=true ∧ q.entry n (q.selector j)=true ∧
      q.write n j=(!q.raw n j) ∧ (q.raw n j ^^ q.bias j)=(state n).record j ∧
      (q.write n j ^^ q.bias j)=(!(state n).record j) := by
  obtain ⟨s,u,_⟩ := scaled h
  obtain ⟨a,b,c,d,_⟩ := Gray.Panel.action q (Nat.le_of_eq s)
  rw [Gray.switch,decide_eq_true s] at a b
  rw [b] at c
  rw [Gray.Panel.correction,b,Bool.and_true,u] at d
  refine ⟨a,b,?_,d,?_⟩
  · exact c.trans (by simp;rfl)
  change (q.result (stretch n) j ^^ q.bias j)=_
  rw [c,←d]
  exact (show ∀ a b : Bool, ((a ^^ true) ^^ b)=(!(a ^^ b)) by decide) _ _

theorem forward {n j : Nat} (h : j=index n) :
    let m := n+2^j
    let v := q.write n j ^^ q.bias j
    q.entry m (q.receiver j)=v ∧ q.entry m (q.selector (j+1))=v ∧
      q.write m (j+1)=(q.raw m (j+1) ^^ v) ∧
      (q.raw m (j+1) ^^ (q.bias (j+1) && v))=(state n).record (j+1) := by
  obtain ⟨s,_,b⟩ := scaled h
  have t := q.transport n j
  have a := q.use s
  have u := t (q.receiver j) (q.decreasing (show j+1<j+3 by omega))
  have c := t (q.selector (j+1))
    (Int.lt_trans (q.decreasing (show j+1+1<j+3 by omega)) (q.range (j+1)).1)
  have r : j+1≤index (stretch (n+2^j)) := by
    have g := (Gray.promoted h).1
    rw [←(scaled (rfl : index (n+2^j)=_)).1]
    exact g
  have f := Gray.Panel.action q r
  dsimp only
  have p : q.entry (n+2^j) (q.selector (j+1))=(q.write n j ^^ q.bias j) :=
    c.trans a.2.1
  refine ⟨u.trans a.1,p,?_,?_⟩
  · rw [←p]
    exact f.2.2.1
  rw [←p]
  have e := t (q.receiver (j+1)) (q.decreasing (show j+1+1<j+3 by omega))
  rw [raw,e,c]
  have v := (Gray.Panel.action q (Gray.promoted s).1).2.2.2.1
  rw [Gray.restoredInterval s,b,decide_eq_false (by omega : j+1≠j),
    decide_eq_false (by omega : j+1+1≠j),Bool.xor_false,Bool.xor_false] at v
  exact v

end Panel
end Rule30.Rotor.Front.Pair.Compass.Turn
