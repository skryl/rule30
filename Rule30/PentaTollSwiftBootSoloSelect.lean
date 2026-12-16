import Rule30.PentaTollSwiftBootSoloMarks

/-! Two fixed physical placements for a third marker. One merges
two high markers into a single bit. The other inserts an extra one.
Each row has two complete copies of the resulting word. The six
raw site-220 readings are a separate finite premise in each case. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Select
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def pins (insert : Bool) : Marks :=
  ⟨0xF2E,17,if insert then 25460 else 25220,by decide,by cases insert <;> decide⟩

def depth (insert b c : Bool) := if insert && b && c then 3 else 2
def word (insert a b c : Bool) := if insert && b && c then [a,true,true] else [a,b || c]
def report (insert a b c : Bool) (j : Nat) :=
  let d := depth insert b c
  if j<2*d then if j%d=0 then a else b || c
  else if j=4 then !(insert && !b && c && a)
  else !(!insert && b && c && !a)

def Test (insert : Bool) := (pins insert).Check 5 (report insert)
def row (insert a b c : Bool) := (pins insert).load a b c

variable {insert : Bool}

theorem size (insert b c : Bool) : depth insert b c=2 ∨ depth insert b c=3 := by
  unfold depth
  split <;> simp

theorem input (insert a b c : Bool) :
    let x := row insert a b c
    x 220=a ∧ x 237=b ∧ x (if insert then 25680 else 25440)=c := by
  refine ⟨(pins insert).first a b c,?_,?_⟩
  · have g := (pins insert).second a b c
    have e : (pins insert).base.testBit (pins insert).near=false := by cases insert <;> decide
    rw [e,Bool.false_xor] at g
    exact g
  have g := (pins insert).third a b c
  cases insert <;> exact g

theorem Test.trace (h : Test insert) (a b c : Bool) (j : Nat) (l : j≤5) :
    seen (row insert a b c) j=report insert a b c j ∧
    emit (row insert a b c) j=report insert a b c j := Marks.Check.values h a b c j l

theorem Test.returns (h : Test insert) (a b c : Bool) :
    let d := depth insert b c
    Attached (row insert a b c) d d := by
  have t := size insert b c
  apply (h b).returns a c _ _ (by omega)
  intro j u
  dsimp only [report]
  rw [if_pos (by omega),if_pos (show j<2*depth insert b c by omega),Nat.add_mod_left]

theorem Test.initial (h : Test insert) (a b c : Bool) :
    queue (row insert a b c) (depth insert b c) 0=word insert a b c := by
  have t (j : Nat) (u : j≤5) := (h.trace a b c j u).1
  rw [queue,depth,word]
  split
  · rename_i k
    change [seen (row insert a b c) 0,seen (row insert a b c) 1,seen (row insert a b c) 2]=_
    rw [t 0 (by decide),t 1 (by decide),t 2 (by decide)]
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ : (insert=true ∧ b=true) ∧ c=true := by simpa using k
    rfl
  rename_i k
  change [seen (row insert a b c) 0,seen (row insert a b c) 1]=_
  rw [t 0 (by decide),t 1 (by decide)]
  simp only [report,depth,if_neg k]
  rfl

theorem rotation {x : Row} {d : Nat} (l : 0<d) (h : Attached x d d)
    (s : ∀j,emit x j=seen x j) : queue x d d=queue x d 0 := by
  have r (n k : Nat) (u : k+n≤d) :
      segment (seen x) (d+k) n=segment (seen x) k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [segment,segment,h k (by omega),s,Nat.add_assoc,ih (k+1) (by omega)]
  rw [h.known l d (by omega),queue]
  exact r d 0 (by omega)

theorem Test.rotate (h : Test insert) (a b c : Bool) :
    let d := depth insert b c
    let x := row insert a b c
    queue x d 0=word insert a b c ∧ queue x d d=word insert a b c ∧
      ∀j,j≤d → (queue x d j).head?=some (run x (69537*j) 220) ∧ (queue x d j).length=d := by
  have := size insert b c
  have u := h.initial a b c
  have r := h.returns a b c
  exact ⟨u,(rotation (by omega) r (fun j=>(direct.signals a (((pins insert).probe b).body c) j).1)).trans u,
    r.fifo (by omega)⟩

theorem Test.delay (h : Test insert) (b c : Bool) :
    Direct.Through (row insert false b c) (row insert true b c) 220 (depth insert b c-1) := by
  apply Marks.Check.aPath h b c
  · have := size insert b c
    omega
  · cases insert <;> cases b <;> cases c <;> rfl
  cases insert <;> cases b <;> cases c <;> decide

theorem Test.remote (h : Test insert) (a : Bool) (g : Row → Bool)
    (l : ∀x y : Row,(∀i : Int,i<(if insert then 25680 else 25440) → x i=y i) → g x=g y) :
    ∃c : Bool,g (row insert a false c)≠seen (row insert a false c) 1 := by
  apply (h false).needed a 1 (by decide) _ g
  · cases insert <;> exact l
  cases insert <;> cases a <;> decide

theorem Test.trail (h : Test insert) (a : Bool) :
    Direct.Through (row insert a false false) (row insert a false true)
      (if insert then 25680 else 25440) 2 := by
  have g := (h false).path a 2 (by decide)
    (by cases insert <;> cases a <;> rfl) (by cases insert <;> cases a <;> decide)
  cases insert <;> exact g

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Select
