import Rule30.CompassBellApertureSevenSoundPortLogicSource

/-! A 48-bit patch with independent literal switches at 43, 40,
and 38. Both the tape calibration and the loaded program can be
read directly from this row. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
open Rotor.Front.Pair.Compass
open Queue Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open Fast (Clock)

def payload (p a b : Bool) :=
  0xa81d3c8f269c ^^^ (p.toNat <<< 42) ^^^ (a.toNat <<< 39) ^^^ (b.toNat <<< 37)

def physical (p a b : Bool) := Canal.lay 0 0 (payload p a b)
def code := Canal.encode (fun _=>0)
  (fun w=>payload (w.headD false) (w.tail.headD false) (w.tail.tail.headD false))

variable (p a b : Bool)

theorem encoded : code.row [p,a,b]=physical p a b := by rw [code,Canal.encoded];rfl

theorem pins :
    flipCell (physical p a b) 43=physical (!p) a b ∧
    flipCell (physical p a b) 40=physical p (!a) b ∧
    flipCell (physical p a b) 38=physical p a (!b) := by
  have h : payload p a b ^^^ 2^42=payload (!p) a b ∧
      payload p a b ^^^ 2^39=payload p (!a) b ∧
      payload p a b ^^^ 2^37=payload p a (!b) := by
    cases p <;> cases a <;> cases b <;> decide +kernel
  unfold physical
  rw [show (43:Int)=0+1+↑(42:Nat) by decide,show (40:Int)=0+1+↑(39:Nat) by decide,
    show (38:Int)=0+1+↑(37:Nat) by decide,Canal.complement,Canal.complement,
    Canal.complement,h.1,h.2.1,h.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem top : Fast.Top (physical p a b) 1 (payload p a b) := Canal.upper 0 0 _

theorem labels :
    let x := physical p a b
    x 43=p ∧ x 40=a ∧ x 38=b := by
  intro x
  change physical p a b (1+↑(42:Nat))=p ∧ physical p a b (1+↑(39:Nat))=a ∧
    physical p a b (1+↑(37:Nat))=b
  rw [top,top,top]
  cases p <;> cases a <;> cases b <;> decide +kernel

def clock : Clock where
  x := physical p a b
  d := 1+42
  P := 2
  E := Binary.age 0 (tape a b)
  B j := Canal.witness 0 (1+42) (2^(j+1))
  H := (top p a b).returns (k:=42) (by cases p <;> cases a <;> cases b <;> decide +kernel)
  L := by
    intro j
    rw [show 2*2^j=2^(j+1) by rw [Nat.pow_add,Nat.mul_comm]]
    exact (Canal.lower 0 0 (payload p a b)).changed _ _

theorem loaded : Binary.Loaded (clock p a b) (program p) := by
  have e : (List.ofFn fun i : Fin (Fast.raw (program p)).length =>
      (payload p a b).testBit (42+i.val))=Fast.raw (program p) := by
    cases p <;> cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ e
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←top p a b]
  change physical p a b (1+42+↑i.val)=_
  apply congrArg (physical p a b)
  omega

theorem rowRead (n : Nat) :
    let c := clock p a b
    c.E=Binary.age 0 [c.x 40,c.x 38] ∧
    Binary.table c 6 (c.row n)=[c.x 43,true,false,true,false,true] := by
  intro c
  have l : c.x 43=p ∧ c.x 40=a ∧ c.x 38=b := labels p a b
  rw [l.1,l.2.1,l.2.2]
  refine ⟨rfl,?_⟩
  exact (Binary.read c (loaded p a b) n).trans (by cases p <;> rfl)

def duration (k : Nat) := Binary.elapsed (program p) (tape a b) k
def time (k : Nat) := 2*duration p a b k
def Live (k : Nat) := Flare.Focus.Path.live (program p) (tape a b) k

theorem rankAt {i : Nat} (h : Live p a b i) :
    let c := clock p a b
    let n := duration p a b i
    let s := source p a b i
    Binary.State c s n ∧
    (∀j v,Binary.parse c 6 (c.row n) j v=true ↔ i=j ∧ v=s.tape) ∧
    ((∃t,Binary.Move c [1,1,2,0,2] (c.row n) t) ↔ ¬CTS.halted s) := by
  intro c n s
  obtain ⟨u,e,l⟩ := Binary.reaches (c:=c) (w:=tape a b) rfl h
  have g : Binary.State c s n := ⟨i,u,e,l⟩
  exact ⟨g,Binary.parsed c e l,(Binary.transition c (loaded p a b) g).1⟩

theorem command {i : Nat} (h : Live p a b (i+1)) :
    let c := clock p a b
    let n := duration p a b i
    Binary.parse c 6 (c.row n) i (source p a b i).tape=true ∧
      ∃t,0<t ∧ (∀d,Binary.Move c [1,1,2,0,2] (c.row n) d ↔ d=t) ∧
        n+t=duration p a b (i+1) ∧ Binary.State c (source p a b (i+1)) (n+t) := by
  intro c n
  rw [show source p a b (i+1)=CTS.next (source p a b i) from Flare.Focus.Path.successor ..]
  exact (Binary.move (loaded p a b) (w:=tape a b) rfl h).2

theorem earlier {j k : Nat} (h : Live p a b k) (g : j<k) :
    time p a b j<time p a b k :=
  Nat.mul_lt_mul_of_pos_left (Binary.earlier (loaded p a b) (w:=tape a b) rfl h g) (by decide)

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
