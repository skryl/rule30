import Rule30.TrackSpoolEdgeRun
import Rule30.TrackSpoolFiveRails

/-! Every target bit is represented on two fixed initial sites.
At all ordinary 24-step return offsets, one panel simultaneously
exhibits copies of that bit, its complement and both constants.
Index zero selects the constant true control panel. -/
namespace Rule30.TrackSpool.Edge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

def index (j : Nat) := 28+21*j
def port : Nat → Nat | 0 => 2 | j+1 => index j
def bit (v : Word) (j : Nat) := (true::v)[j]?.getD false
def aim (z : Int) (r j : Nat) := z-↑(Second.span r*j)
def bank (z : Int) (r j : Nat) := Second.post (aim z r (port j)) r
def state (b : Bool) : Five.Count := if b then .three else .four
def Rails (x : Row) (s : Nat) (z : Int) (r : Nat) (v : Word) :=
  ∀j,j≤v.length → Cross.view x s (bank z r j) (Second.width r)=Cross.fill (Five.panel (state (bit v j))) r

variable {x : Row} {z : Int} {j k m n s r d e : Nat} {u v w : Word} {p b : Bool}

theorem split (v : Word) (j : Nat) (h : j<v.length) :
    ∃a b : Word,v=a++(v[j]::b) ∧ a.length=j := by
  induction v generalizing j with
  | nil => contradiction
  | cons c v ih =>
    cases j
    · exact ⟨[],v,rfl,rfl⟩
    rename_i j
    obtain ⟨a,b,g,l⟩ := ih j (by simpa using h)
    exact ⟨c::a,b,congrArg (List.cons c) g,by simp [l]⟩

theorem localCell (d : Nat) (p : Bool) (h : j<v.length) :
    ∃a b : Word,fixed d p v=a++(cell v[j]++b) ∧ a.length=18+21*j ∧
      a.count false=3+4*j := by
  obtain ⟨a,b,g,l⟩ := split v j h
  let head := [false,false,false]++Lanes.ones 15
  refine ⟨head++a.flatMap cell,b.flatMap cell++suffix (quarter d) v.length p,?_,?_,?_⟩
  · have e : v.flatMap cell=a.flatMap cell++(cell v[j]++b.flatMap cell) := by
      exact (congrArg (List.flatMap cell) g).trans List.flatMap_append
    rw [fixed,body,e,List.append_assoc,List.append_assoc,List.append_assoc];rfl
  · rw [List.length_append,(cellsSize _).1,l];rfl
  rw [List.count_append,(cellsSize _).2,l];rfl

theorem initial (d : Nat) (p : Bool) (h : j<v.length) :
    (fixed d p v)[index j]?=some v[j] ∧ (fixed d p v)[index j+10]?=some (!v[j]) := by
  obtain ⟨a,b,t,g,_⟩ := localCell d p h
  have e : index j=a.length+10 := by unfold index;omega
  rw [t,e,List.getElem?_append_right (l₁:=a) (by omega),List.getElem?_append_right (l₁:=a) (by omega),
    show a.length+10-a.length=10 by omega,show a.length+10+10-a.length=20 by omega,
    List.getElem?_append_left (by rw [(cellSize _).1];decide),
    List.getElem?_append_left (by rw [(cellSize _).1];decide)]
  cases v[j] <;> decide

theorem sites (z : Int) (r d : Nat) (p : Bool) (h : j<v.length) :
    let x := Second.load z r (fixed d p v)
    x (Clear.site z (2*r+5) (index j))=v[j] ∧
    x (Clear.site z (2*r+5) (index j+10))=(!v[j]) :=
  ⟨Clear.mark (by omega) (initial d p h).1,Clear.mark (by omega) (initial d p h).2⟩

theorem forward (h : Five.Live x s z (Five.Count.label n) r (u++v)) :
    Five.Live x s (aim z r u.length) (Five.Count.label (n+u.count false)) r v := by
  induction u generalizing n z with
  | nil => simpa [aim] using h
  | cons b u ih =>
    have g := (Five.pass h).1
    rw [Five.Count.step] at g
    have q := ih g
    have f : n+(if b then 0 else 1)+u.count false=n+(b::u).count false := by
      cases b <;> simp <;> omega
    have a : aim (Second.lower z r) r u.length=aim z r (b::u).length := by
      rw [aim,aim,List.length_cons,Nat.mul_succ,Int.natCast_add,Second.lower];omega
    rwa [a,f] at q

theorem rails (g : Five.Live x s z .zero r (fixed d p v)) : Rails x s z r v := by
  intro j h
  cases j with
  | zero =>
    have a := (Five.pass (Five.pass g).1).1
    have e : aim z r 2=Second.lower (Second.lower z r) r := by
      unfold aim Second.lower;omega
    rw [bank,port,e]
    exact (Five.parts a).2.2
  | succ j =>
    have l : j<v.length := by omega
    obtain ⟨a,b,t,w,c⟩ := localCell d p l
    have y : fixed d p v=(a++Lanes.ones 10)++(v[j]::((Lanes.ones 5++
        [false,false,false,true,!v[j]])++b)) := by
      rw [t,cell];simp only [List.append_assoc,List.cons_append]
    rw [y] at g
    have f := forward (n:=0) g
    have len : (a++Lanes.ones 10).length=index j := by simp [Lanes.ones,w,index];omega
    have endBit : Five.Count.label (0+(a++Lanes.ones 10).count false)=.three := by
      simp [Lanes.ones,List.count_append,List.count_replicate,c,
        show 3+4*j=4*j+3 by omega,Five.Count.label]
      omega
    rw [len,endBit] at f
    rw [bank,port,bit,List.getElem?_cons_succ,List.getElem?_eq_getElem l]
    have t' : Five.Count.three.move v[j]=state v[j] := by cases v[j] <;> rfl
    have a := (Five.parts f).2.2
    rw [t'] at a
    exact a

theorem physical (z : Int) (a : Second.span r*(fixed d p v).length≤e) :
    Rails (Second.load z r (fixed d p v)) (Second.time e) (Second.top z r) r v :=
  rails (Five.ordinary a z)

theorem pins (h : Rails x s z r v) (a : j≤v.length) (l : k<r) :
    let f := Five.probe (run x s) s (bank z r j) k
    f 7=bit v j ∧ f 0=(!bit v j) ∧ f 8=true ∧ f 1=false := by
  dsimp only
  rw [Five.point (h j a) l (by decide),Five.point (h j a) l (by decide),
    Five.point (h j a) l (by decide),Five.point (h j a) l (by decide)]
  cases bit v j <;> decide

end Rule30.TrackSpool.Edge
