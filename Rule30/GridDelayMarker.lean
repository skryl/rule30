import Rule30.GridDelayDelivery

/-!
The register has a fixed start test. The first occurrence of a
three-cell space-time pattern ends at contact, with no consultation
of a word, delay, or phase index. The test is also expressible on
one spatial window of twelve sites.
-/
namespace Rule30.Grid.DelayWord.Marker
open Ruler (frame)
open Supply (row time)
open ForwardLoom.Weave (pair)

def initial (y : Row) := y 0=false ∧ frame y 2 (-1)=true ∧ frame y 5 0=false
def seen (y : Row) (t : Nat) := initial (frame y t)
def first (y : Row) (t : Nat) := seen y t ∧ ∀ i<t,¬seen y i

theorem window (x y : Row) (h : ∀ i,-1≤i → i≤10 → x i=y i) :
    initial x ↔ initial y := by
  have a : frame x 2 (-1)=frame y 2 (-1) := by
    apply light_cone;intro i lo hi;exact h _ (by omega) (by omega)
  have b : frame x 5 0=frame y 5 0 := by
    apply light_cone;intro i lo hi;exact h _ (by omega) (by omega)
  rw [initial,initial,h 0 (by decide) (by decide),a,b]

theorem raw (y : Row) (t : Nat) :
    seen y t ↔ Rule30.run y t (↑t)=false ∧ Rule30.run y (t+2) (↑t+1)=true ∧
      Rule30.run y (t+5) (↑t+5)=false := by
  rw [seen,initial,←Ruler.add,←Ruler.add,frame,frame,frame,Int.zero_add,
    show (-1:Int)+↑(t+2:Nat)=↑t+1 by omega,show (0:Int)+↑(t+5:Nat)=↑t+5 by omega]

def lower (t : Nat) := Nat.testBit 0x16acd735d (t%34)
def lead (t : Nat) := (pair (17+t)).testBit 0
def right (t : Nat) := (pair (17+t)).testBit 1

theorem finite : ∀ j : Fin 34,
    lower (j.val+1)=localRule (lower j.val) (lead j.val) (right j.val) ∧
    (lead j.val=false → lower (j.val+2)=true → lead (j.val+5)=true) := by decide +kernel

theorem phase (t : Nat) :
    lower (t+1)=localRule (lower t) (lead t) (right t) ∧
    (lead t=false → lower (t+2)=true → lead (t+5)=true) := by
  have q := finite ⟨t%34,by omega⟩
  dsimp only [lower,lead,right,pair] at q ⊢
  rw [Nat.mod_mod,show (t%34+1)%34=(t+1)%34 by omega,
    show (t%34+2)%34=(t+2)%34 by omega,show (17+t%34)%34=(17+t)%34 by omega,
    show (17+(t%34+5))%34=(17+(t+5))%34 by omega] at q
  exact q

variable {y : Row} {t : Nat} {s : Bool}
theorem trace (h : Supply.Contact y t s) (i : Nat) (l : i<t) :
    frame y i 0=lead i ∧ frame y i 1=right i :=
  ⟨h.1 i l 0 (by decide),h.1 i l 1 (by decide)⟩

theorem follow (h : Supply.Contact y t s) (z : y (-1)=true) (i : Nat) (l : i≤t) :
    frame y i (-1)=lower i := by
  induction i with
  | zero => rw [Ruler.origin,z];rfl
  | succ i ih =>
    obtain ⟨a,b⟩ := trace h i (by omega)
    rw [HiddenTile.advance,ih (by omega),show (-1:Int)+1=0 by omega,
      show (-1:Int)+2=1 by omega,a,b,(phase i).1]

theorem busy (h : Supply.Contact y t s) (z : y (-1)=true) (i : Nat) (l : i+5<t) :
    ¬seen y i := by
  rw [seen,initial,←Ruler.add,←Ruler.add,(trace h _ (by omega)).1,follow h z _ (by omega),
    (trace h _ l).1]
  rintro ⟨a,b,c⟩
  exact Bool.false_ne_true (c.symm.trans ((phase i).2 a b))

theorem onset (h : Supply.Contact y t s) (z : y (-1)=true) (i : Nat)
    (l : i+5=t) (r : t%34=11 ∨ t%34=19) : first y i := by
  refine ⟨?_,fun j g => busy h z _ (by omega)⟩
  have x := h.2 0 (by decide)
  have p : frame y t 0=false := x.trans
    (show (ForwardLoom.Weave.tip s).testBit 0=false by cases s <;> rfl)
  rw [seen,initial,←Ruler.add,←Ruler.add,l,p,(trace h _ (by omega)).1,
    follow h z _ (by omega),lead,lower,pair]
  rcases r with a|a
  · rw [show (17+i)%34=23 by omega,show (i+2)%34=8 by omega];decide
  rw [show (17+i)%34=31 by omega,show (i+2)%34=16 by omega];decide

theorem detects (x u v : Word) (l : x.length=u.length) (k i : Nat) :
    first (row x u v k 1) i ↔ i+5=time x u v k := by
  let t := time x u v k
  have e := Running.arrives x u v k
  unfold Running.tick Running.start at e
  have q : 5≤t ∧ (t%34=11 ∨ t%34=19) := by unfold t;split at e <;> omega
  have g := Supply.ready x u v l k 1
  have z : row x u v k 1 (-1)=true := by rw [Supply.original _ _ _ _ _ _ (by decide)];rfl
  have d := onset g z (t-5) (by change t-5+5=t;omega) q.2
  constructor
  · intro h
    rcases Nat.lt_trichotomy i (t-5) with a|a|a
    · exact False.elim (d.2 _ a h.1)
    · change i+5=t;omega
    exact False.elim (h.2 _ a d.1)
  exact fun b => onset g z i b q.2

theorem starts (x u v : Word) (l : x.length=u.length) (k : Nat) :
    ∃ t,first (row x u v k 1) t := by
  refine ⟨time x u v k-5,(detects x u v l k _).mpr ?_⟩
  rw [Running.arrives]
  unfold Running.tick Running.start
  split <;> omega

end Rule30.Grid.DelayWord.Marker
