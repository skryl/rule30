import Rule30.DoubleLiveRouteMirror

/-!
A single physical column suffices. Phases 58, 60 and 61 of each
64-tick slot give the first bead, XOR and AND. Read the control
words and terminal bit directly on the AND phases. Decode the
clock flags with XOR at the other phases.
-/
namespace Rule30.Two.Grid.Mirror.Column
open Ray (Label Table State)
open Double.Live

variable {m h t x y n k : Nat} {p : Table m} {s : State m}
  {z : Row} {a b c : Train}

def column (z : Row) : Train := fun i => run z i 1
def first (a : Train) (i : Nat) := a (64*i+58)
def second (a : Train) (i : Nat) := first a i ^^ a (64*i+60)
def wire (a : Train) (i : Nat) := a (64*i+61)

theorem read (g : Fits z b c) (i : Nat) :
    first (column z) i=b i ∧ second (column z) i=c i ∧ wire (column z) i=(b i && c i) := by
  refine ⟨Route.first g i,?_,(g.compare i).1⟩
  unfold second first column
  rw [show 64*i+60=64*i+59+1 by omega,run,Rule30.step,localRule]
  change (run z (64*i+58) 1 ^^
    (run z (64*i+59) 0 ^^ (run z (64*i+59) 1 || run z (64*i+59) 2)))=c i
  obtain ⟨_,_,u,v,w⟩ := g.heads i
  rw [Route.first g i,u,v,w]
  cases b i <;> cases c i <;> rfl

def label (m : Nat) (a : Train) := number (fun i => wire a (4+i)) (bits m)
def route (m : Nat) (a : Train) :=
  select (fun d => number (fun i => wire a (lane m d i)) (bits m))
def block (m : Nat) (a : Train) (k : Nat) := drop a (radius m*k)
def probe (m : Nat) (a : Train) (k : Nat) :=
  !first (block m a k) 0 && first (block m a k) (direction (route m a)+1)
def Found (m : Nat) (a : Train) (k : Nat) :=
  probe m a k=true ∧ ∀ j<k, probe m a j=false
def length (m : Nat) (a : Train) (k : Nat) :=
  twice k (label m a) (destination (label m a) (route m a)) (second (block m a k) 0)
def Finished (m : Nat) (a : Train) := ∃ k, Found m a k ∧ second (block m a k) 1=true

inductive Reach (m : Nat) (a : Train) : Nat → Nat → Prop where
  | start : Reach m a 0 0
  | more {t i k : Nat} : Reach m a t i →
      Found m (block m a i) k → second (block m (block m a i) k) 1=false →
      Reach m a (t+1) (i+length m (block m a i) k)

def accepts (m : Nat) (a : Train) :=
  ∃ t i, Reach m a t i ∧ wire (block m a i) 2=true

theorem block_eq (m : Nat) (z : Row) (k : Nat) :
    block m (column z) k=column (sample m z k) := by
  funext i
  simp only [block,drop,column,sample,run_add]

theorem observe (m : Nat) (g : Fits z b c) (k : Nat) :
    probe m (column z) k=hit m z k ∧
    second (block m (column z) k) 0=orientation (sample m z k) ∧
    second (block m (column z) k) 1=final (sample m z k) := by
  have e : Fits (sample m z k) (drop b (span m*k)) (drop c (span m*k)) := by
    rw [sample,radius,Nat.mul_assoc]
    exact g.after _
  rw [probe,block_eq,(read e _).1,(read e _).1,(read e _).2.1,(read e _).2.1]
  rw [hit,beacon,orientation,final,(Route.raw e).1,(Route.raw e).2.1,Route.first e,
    show 123=64*1+59 by rfl,e.emit,level_c,Bool.not_not]
  exact ⟨rfl,rfl,rfl⟩

theorem found (m : Nat) (g : Fits z b c) (k : Nat) :
    Found m (column z) k ↔ First m z k := by
  simp only [Found,First,(observe m g _).1]

theorem length_eq (m : Nat) (g : Fits z b c) (k : Nat) :
    length m (column z) k=wait m z k := by
  rw [length,(observe m g _).2.1];rfl

theorem finished (m : Nat) (g : Fits z b c) :
    Finished m (column z) ↔ Last m z := by
  simp only [Finished,Last,found m g,(observe m g _).2.2]

private theorem legal (v : Visit m (installed p h s) t z) : ∃ b c, Fits z b c := by
  obtain ⟨_,_,_,g⟩ := v.reached.2
  exact ⟨_,_,g⟩

theorem travel (m : Nat) (z : Row) (i j : Nat) :
    sample m z (i+j)=sample m (sample m z i) j := by
  rw [sample,sample,sample,Nat.mul_add,run_add]

theorem aligned (p : Table m) (h : Nat) (s : State m)
    (r : Reach m (column (installed p h s)) t n) :
    Visit m (installed p h s) t (sample m (installed p h s) n) := by
  induction r with
  | start => rw [sample,Nat.mul_zero];exact .start
  | @more t i k _ f e ih =>
    obtain ⟨b,c,g⟩ := legal ih
    rw [block_eq,found _ g] at f
    rw [block_eq m (installed p h s),(observe m g k).2.2] at e
    rw [travel,block_eq,length_eq _ g]
    exact .more ih ⟨k,f,e,rfl⟩

theorem complete (v : Visit m (installed p h s) t z) :
    ∃ i, Reach m (column (installed p h s)) t i ∧ z=sample m (installed p h s) i := by
  induction v with
  | start => exact ⟨0,.start,by rw [sample,Nat.mul_zero];rfl⟩
  | more d u ih =>
    obtain ⟨i,r,rfl⟩ := ih
    obtain ⟨b,c,g⟩ := legal d
    obtain ⟨k,f,e,rfl⟩ := u
    refine ⟨_,.more (k:=k) r ?_ ?_,?_⟩
    · rw [block_eq,found _ g];exact f
    · rw [block_eq m (installed p h s),(observe m g k).2.2];exact e
    rw [travel,block_eq,length_eq _ g]

theorem report (p : Table m) (h : Nat) (s : State m)
    (r : Reach m (column (installed p h s)) t n) :
    let a := block m (column (installed p h s)) n
    let u := iterateSource (step p) s t
    label m a=u.pc.val ∧ wire a 0=decide (0<u.x) ∧ wire a 1=decide (0<u.y) ∧
      route m a=exit p u ∧ (wire a 2=true ↔ stopped p u) ∧
      (Finished m a ↔ t=h) := by
  have v := aligned p h s r
  obtain ⟨b,c,g⟩ := legal v
  have d := v.reached.2.packet v.reached.1
  dsimp only
  rw [block_eq]
  refine ⟨d.pc,?_,?_,d.choice,?_,(finished _ g).trans (Mirror.report v).2.2.2.2.2⟩
  · exact (d.signal (i:=0) (by unfold span;omega)).trans rfl
  · exact (d.signal (i:=1) (by unfold span;omega)).trans rfl
  change Grid.signal _ 2=true ↔ _
  rw [d.signal (by unfold span;omega),stopped]
  cases p (iterateSource (step p) s t).pc <;>
    simp [program,operands,Ray.done,show 2<4+bits m by omega]

theorem bounded (p : Table m) (h : Nat) (s : State m) :
    accepts m (column (installed p h s)) ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  constructor
  · rintro ⟨t,i,r,e⟩
    exact ⟨t,(aligned p h s r).reached.1,(report p h s r).2.2.2.2.1.mp e⟩
  rintro ⟨t,l,e⟩
  obtain ⟨w,v⟩ := returns p h s l
  obtain ⟨i,r,_⟩ := complete v
  exact ⟨t,i,r,(report p h s r).2.2.2.2.1.mpr e⟩

end Rule30.Two.Grid.Mirror.Column
