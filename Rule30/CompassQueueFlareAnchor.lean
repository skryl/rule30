import Rule30.CompassQueueFlareDriftSwitchResult

/-! A fixed pair of sites on the stationary shield. Two independent inputs travel one cell in one tick. Replacing the two received cells restores the entire unedited next row even for an arbitrary eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Center (word_bit)
open Center.Reverse (word short)
open Drift.Scan.Switch (field)

def atSite (q : Nat) (j : Int) := j+286*↑q
def Ready (x : Row) (q : Nat) := Cut.Locked (field x q) 9
def put (x : Row) (p : Int) (b : Bool) : Row := fun j => if j=p then b else x j
def load (x : Row) (q : Nat) (a b : Bool) :=
  put (put x (atSite q 3) b) (atSite q 8) (!a)
def child (x : Row) (q : Nat) (a b : Bool) :=
  put (put x (atSite q 4) (!b)) (atSite q 9) a

variable {x : Row} {q : Nat} {p : Int}

theorem Ready.lap (h : Ready x q) (n : Nat) : Ready (run x (11*n)) q := by
  have g := Cut.Locked.keep h (by decide) (11*n)
  rw [field,slideRun,show (9+11*n)%11=9 by omega] at g
  exact g

theorem Ready.west (h : Ready x q) {p : Int} (l : p<atSite q 6) : x p=bit (77+p) := by
  have v := h.1 (p-286*↑q) (by unfold atSite at l;omega)
  rw [field,slide,Int.sub_add_cancel] at v
  rw [v];exact same (by omega)

def strip (x : Row) (q : Nat) := word x (atSite q 6) 10

theorem Ready.mask (h : Ready x q) :
    (Flare.shield 9).testBit (strip x q%512)=true := by
  have v := h.2
  rw [field,slideWord] at v
  rw [strip,show 512=2^9 by decide,Port.shrink _ _ 10 9 (by decide)]
  exact v

theorem Ready.bits (h : Ready x q) :
    x (atSite q 2)=true ∧ x (atSite q 3)=true ∧ x (atSite q 4)=true ∧
    x (atSite q 5)=false ∧ x (atSite q 6)=false ∧ x (atSite q 7)=true ∧
    x (atSite q 8)=true ∧ x (atSite q 9)=true := by
  have table : ∀ i : Fin 512,(Flare.shield 9).testBit i.val=true →
      i.val.testBit 0=false ∧ i.val.testBit 1=true ∧ i.val.testBit 2=true ∧
      i.val.testBit 3=true := by decide +kernel
  have w := h.2
  rw [field,slideWord] at w
  have k := short x (6+286*↑q) 9
  rw [show (2:Nat)^9=512 by decide] at k
  have v := table ⟨_,k⟩ w
  dsimp only at v
  rw [word_bit _ _ (show 0<9 by decide),word_bit _ _ (show 1<9 by decide),
    word_bit _ _ (show 2<9 by decide),word_bit _ _ (show 3<9 by decide)] at v
  have f (r : Int) (e : r<6) : x (atSite q r)=bit (77+r) := by
    rw [h.west (by unfold atSite;omega)];exact same (by unfold atSite;omega)
  rw [f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)]
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  unfold atSite
  simpa only [show 6+286*(q:Int)+↑(0:Nat)=6+286*↑q by omega,
    show 6+286*(q:Int)+↑(1:Nat)=7+286*↑q by omega,
    show 6+286*(q:Int)+↑(2:Nat)=8+286*↑q by omega,
    show 6+286*(q:Int)+↑(3:Nat)=9+286*↑q by omega] using v

theorem onestep (l : x (p-1)=true) (r : x (p+1)=true) (b : Bool) :
    Rule30.step (put x p b)=put (Rule30.step x) (p+1) (!b) := by
  funext j
  by_cases i : j=p-1
  · subst j
    simp only [Rule30.step,put,if_neg (show p-1≠p+1 by omega),
      if_neg (show p-1≠p by omega),if_neg (show p-1-1≠p by omega),l,localRule,Bool.true_or]
  by_cases e : j=p
  · subst j
    simp only [Rule30.step,put,if_neg (show p≠p+1 by omega),if_neg (show p-1≠p by omega),
      if_neg (show p+1≠p by omega),r,localRule,Bool.or_true]
  by_cases f : j=p+1
  · subst j
    simp only [Rule30.step,put,if_pos rfl,if_neg (show p+1≠p by omega),
      if_neg (show p+1+1≠p by omega),Int.add_sub_cancel,r,localRule,Bool.true_or,Bool.xor_true,if_true]
  rw [put,if_neg f,Rule30.step,Rule30.step,put,if_neg (by omega),put,if_neg e,put,if_neg (by omega)]

theorem transfer (h : Ready x q) (a b : Bool) :
    Rule30.step (load x q a b)=child (Rule30.step x) q a b := by
  obtain ⟨p,_,r,_,_,s,_,v⟩ := h.bits
  have g : put x (atSite q 3) b (atSite q 8-1)=true := by
    rw [put,if_neg (by unfold atSite;omega),show atSite q 8-1=atSite q 7 by unfold atSite;omega,s]
  have f : put x (atSite q 3) b (atSite q 8+1)=true := by
    rw [put,if_neg (by unfold atSite;omega),show atSite q 8+1=atSite q 9 by unfold atSite;omega,v]
  rw [load,onestep g f,child,Bool.not_not,show atSite q 8+1=atSite q 9 by unfold atSite;omega]
  rw [onestep (p:=atSite q 3) (by rw [show atSite q 3-1=atSite q 2 by unfold atSite;omega,p])
    (by rw [show atSite q 3+1=atSite q 4 by unfold atSite;omega,r]),
    show atSite q 3+1=atSite q 4 by unfold atSite;omega]

theorem identity (h : Ready x q) : load x q false true=x := by
  obtain ⟨_,a,_,_,_,_,b,_⟩ := h.bits
  funext j
  rw [load,put];split
  · subst j;exact b.symm
  rw [put];split
  · subst j;exact a.symm
  rfl

theorem rewrite (h : Ready x q) (a b c d : Bool) :
    child (Rule30.step (load x q a b)) q c d=Rule30.step (load x q c d) := by
  rw [transfer h,transfer h]
  funext j
  unfold child put
  split <;> simp_all only [if_true,if_false] <;> split <;> rfl

theorem repair (h : Ready x q) (a b : Bool) :
    child (Rule30.step (load x q a b)) q false true=Rule30.step x := by
  rw [rewrite h,identity h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor
