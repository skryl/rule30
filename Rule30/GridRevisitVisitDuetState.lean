import Rule30.GridRevisitVisitDuetData

/-!
A datum consists of one of four addresses in five cells and a free
target bit. A pulse train and a bounded continuation can be checked
on eight representatives independently of every later cell.
-/
namespace Rule30.Grid.Revisit.Visit.Duet
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
open Logic (Six chunk)
variable {s : Tape}

def Data (s : Tape) (a : Nat) (b : Bool) :=
  Stores s (phase 0 a) true ∧ s 5=b

def phaseIndex (k : Phase4) (b : Bool) : Fin 8 :=
  if (chunk 0 true k).testBit 5=b then ⟨k.val,by omega⟩ else ⟨k.val+4,by omega⟩

theorem covers (h : Data s a b) :
    ∃j : Fin 8, j.val%4=a%4 ∧ Six s (chunk 0 true j) := by
  have f : ∀k : Phase4,∀b : Bool, let j := phaseIndex k b
      j.val%4=k.val ∧ (chunk 0 true j).testBit 5=b ∧
      ∀r : Fin 5,(chunk 0 true j).testBit r=(coded (phase 0 k) true).testBit r :=
    by decide +kernel
  let j := phaseIndex ⟨a%4,by omega⟩ b
  obtain ⟨l,e,d⟩ := f ⟨a%4,by omega⟩ b
  have g : phase 0 (a%4)=phase 0 a := by
    apply Fin.ext
    unfold phase
    dsimp only
    omega
  refine ⟨j,l,?_⟩
  intro r v
  by_cases t : r=5
  · rw [t,h.2,e]
  have w := d ⟨r,by omega⟩
  dsimp only at w
  rw [w,g]
  exact h.1 _ (by omega)

def act (k : Nat) (t : Trace) (s : Tape) := fillTrace t.reverse (fillTrace (stack k) s)

def Check (k : Nat) (t : Trace) (v : Nat) :=
  ∀r : Fin 8, Repeat.manyBits t.reverse (chunk 0 true ((r.val+k)%8))%64 =
    (chunk 0 true r.val ^^^ if v.testBit (r.val%4) then 32 else 0)

def Effect (s z : Tape) (a v : Nat) :=
  (∀r<5,z r=s r) ∧ z 5=(s 5 ^^ v.testBit (a%4))

theorem effect (h : Stores s (phase 0 a) true) {m v : Nat} {t : Trace} (f : Check m t v) :
    Effect s (act m t s) a v := by
  obtain ⟨r,l,e⟩ := covers (s:=s) (a:=a) (b:=s 5) ⟨h,rfl⟩
  let j := r.val
  have h : Six s (chunk 0 true (j%8)) := by
    rw [Nat.mod_eq_of_lt (show j<8 from r.isLt)]
    exact e
  have w (k : Nat) (l : k<6) :
      fillTrace (stack m) s k=side 0 true (j+m) k := by
    rw [←Visit.add]
    exact fillLocalMany (fun r l => (h r l).trans (Logic.rotate 0 true j r l).symm)
      _ k l
  have d : Six (fillTrace (stack m) s) (chunk 0 true ((j+m)%8)) :=
    fun k l => (w _ l).trans (Logic.rotate 0 true _ _ l)
  have g := d.feed t.reverse
  have z := f ⟨j%8,by omega⟩
  change Repeat.manyBits _ (chunk 0 true ((j%8+m)%8))%64=
    (chunk 0 true (j%8) ^^^ if v.testBit (j%8%4) then 32 else 0) at z
  rw [show (j%8+m)%8=(j+m)%8 by omega,show j%8%4=j%4 by omega] at z
  have e (r : Nat) (l : r<6) :
      act m t s r=(s r ^^ ((v.testBit (j%4)) && (r==5))) := by
    have q := congrArg (fun w : Nat => w.testBit r) z
    dsimp only at q
    rw [show 64=2^6 from rfl,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
      Nat.testBit_xor,←h _ l,←g _ l] at q
    have low : ∀b : Bool,∀i : Fin 6,(if b then 32 else 0 : Nat).testBit i.val=
        (b && (i.val==5)) := by decide +kernel
    exact q.trans (congrArg (fun z => s r ^^ z) (low _ ⟨r,l⟩))
  constructor
  · intro k l
    rw [e k (by omega),show (k==5)=false by simp;omega]
    simp
  rw [e 5 (by decide),show j%4=a%4 from l]
  simp

theorem transfer (h : Stores s (phase 0 a) true) (i : Nat) :
    Stores (fillTrace (stack i) s) (phase 0 (a+i)) true := by
  have e := h.turns i
  have z : phase (phase 0 a) i=phase 0 (a+i) := by
    apply Fin.ext
    unfold phase
    dsimp only
    omega
  rwa [z] at e

end Rule30.Grid.Revisit.Visit.Duet
