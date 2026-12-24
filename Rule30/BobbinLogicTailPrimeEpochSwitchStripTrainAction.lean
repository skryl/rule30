import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRelease

/-! The arriving bit controls a later write. A high result selects
three ticks and one extra cell, a low result selects two ticks and
no change of width. -/
namespace Rule30.WriteChain.Strip.Head.Train

def branch (d : Bool) := (2+d.toNat,1)

private theorem decideBit {v : Word} {e d : Bool} (h : v.take 4=incoming e d) :
    instruction v=(2,0) ∧
    atBit (rewrite v) 2=d ∧ instruction (rewrite v)=branch d := by
  have r := List.take_append_drop 4 v
  rw [h] at r
  generalize v.drop 4=w at r
  subst v
  have c : instruction (incoming e d++w)=(2,0) := rfl
  have p : Pair (pack (incoming e d++w)) true false := ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  have a := p.yx
  obtain ⟨s,b⟩ := p.written
  have k := Head.step (incoming e d++w)
  rw [c] at k
  change tick (tick (pack (incoming e d++w)))=_ at k
  rw [k] at a s b
  have u : selector (pack (incoming e d++w))=d := by cases e <;> cases d <;> rfl
  refine ⟨c,s.trans u,?_⟩
  rw [instruction,code,Test,a.2.1,a.2.2,s,u]
  cases d with
  | true => rfl
  | false => rw [b u];rfl

theorem decision (e d : Bool) (v : Word) :
    let w := register e d++v
    elapsed w 4=9 ∧ passed w 4=shift e ∧ atBit (tape w 4) 2=d ∧
      instruction (tape w 4)=branch d := by
  obtain ⟨a,b⟩ := arrivalTime e d v
  obtain ⟨c,k,r⟩ := decideBit (arrival e d v)
  dsimp only
  rw [elapsed,passed,c,a,b]
  exact ⟨rfl,rfl,k,r⟩

def launch (n : Nat) (e d : Bool) (v : Word) := line (3+n) (pins e d++v)

def date (n : Nat) := 8*(3+n)+9

def site (n : Nat) (e : Bool) := 4*(3+n)+shift e

def index (n : Nat) := 3*(3+n)+4

theorem choice (n : Nat) (e d : Bool) (v : Word) :
    let w := launch n e d v
    let t := index n
    let x := result e d n
    elapsed w t=date n ∧ passed w t=site n e ∧ atBit (tape w t) 2=x ∧
      instruction (tape w t)=branch x := by
  obtain ⟨u,h⟩ := held e d v n
  obtain ⟨a,b,c⟩ := arrives (pins e d++v) (3+n)
  obtain ⟨g,p,k,r⟩ := decision e (result e d n) u
  dsimp only
  rw [launch,index,split,splitTime,splitPlace,a,b,c,h,g,p]
  exact ⟨rfl,rfl,k,r⟩

theorem write (n : Nat) (e d : Bool) (v : Word) :
    let w := launch n e d v
    let t := index n
    let x := result e d n
    (tape w (t+1)).length=(tape w t).length+x.toNat ∧
      elapsed w (t+1)=date n+(2+x.toNat) ∧ passed w (t+1)=site n e+1 ∧
      invert (tape w (t+1)) (t+1)=w := by
  obtain ⟨a,b,_,k⟩ := choice n e d v
  have g := width (tape (launch n e d v) (index n))
  rw [k,branch] at g
  dsimp only at g ⊢
  refine ⟨?_,?_,?_,back _ _⟩
  · rw [tape];omega
  · rw [elapsed,a,k];rfl
  rw [passed,b,k];rfl

end Rule30.WriteChain.Strip.Head.Train
