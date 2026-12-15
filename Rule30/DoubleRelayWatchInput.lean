import Rule30.DoubleRelayWatchBorrow

/-!
One effective encoding for all independent input pairs. A unary Y
prefix ends at the first zero and the remaining word is little-endian
binary X. The deliberately wide quiet margins are linear in Y and
the bit length of X. Both exterior words are fixed.
-/
namespace Rule30.Two.Feedback.Five.Watch

namespace Layout

def left (c : Layout) : Int := -80*(c.size:Int)
def length (c : Layout) :=
  80*c.size+6*(5+device.turns+c.delay)+9*c.width+2

theorem right (c : Layout) : c.left+↑c.length=c.station+2 := by
  unfold left length station
  omega

private theorem stationary (t : Nat) : run Wall.stripe t=Wall.stripe := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    funext j
    have e (j : Int) : Wall.stripe j=decide (j%2=1) := rfl
    rw [Rule30.step,e,e,e]
    rcases (show j%2=0 ∨ j%2=1 by omega) with h|h
    · rw [decide_eq_true (by omega : (j-1)%2=1),decide_eq_true (by omega : (j+1)%2=1),h];rfl
    rw [decide_eq_false (by omega : (j-1)%2≠1),decide_eq_false (by omega : (j+1)%2≠1),h];rfl

variable {c : Layout} {a n : Nat} (q : Bool)

theorem west (fit : a<2^c.width) (ok : n≤c.capacity) (j : Int) (hj : j<c.left) :
    c.board a q n j=Wall.stripe j := by
  have b := Nat.le_trans ok c.covers
  have e := c.approach a q c.limit (c.limit-n) (by omega)
  rw [show c.limit-(c.limit-n)=n by omega] at e
  rw [← e]
  have s : Pad.Fixed (c.core a q) c.size := Handoff.exterior (Receiver.live (c.ready q fit).1)
  have u : c.ticks (c.limit-n)≤13*c.size := by
    have d : c.ticks (c.limit-n)≤c.ticks c.limit := Nat.mul_le_mul_left _ (by omega)
    rw [total] at d
    rw [size,Handoff.span,c.parts.2.2]
    omega
  refine Eq.trans (light_cone (y:=Wall.stripe) ?_) (congrFun (stationary _) j)
  intro i _ hi
  rw [← c.shifted]
  change c.core a q (i-6*↑c.size)=Wall.stripe i
  rw [s _ (by unfold left at hj;omega)]
  simp only [Wall.stripe,show (i-6*↑c.size)%2=1 ↔ i%2=1 by omega]

theorem east (a n : Nat) (j : Int) (hj : c.left+↑c.length≤j) :
    c.board a q n j=false := by
  rw [right] at hj
  exact c.far a q n _ (by unfold head;omega)

end Layout

def value : List Bool → Nat
  | [] => 0
  | b::w => b.toNat+2*value w

def parse : List Bool → Nat × Nat
  | [] => (0,0)
  | false::w => (value w,0)
  | true::w => ((parse w).1,(parse w).2+1)

def bits (a : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => decide (a%2=1)::bits (a/2) k

def word (a b : Nat) := List.replicate b true ++ false::bits a (a.log2+1)

theorem value_bits (a k : Nat) (fit : a<2^k) : value (bits a k)=a := by
  induction k generalizing a with
  | zero => rw [bits,value];omega
  | succ k ih =>
    rw [Nat.pow_succ] at fit
    rw [bits,value,ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr fit)]
    rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;> simp [h] <;> omega

theorem parsed (a b : Nat) : parse (word a b)=(a,b) := by
  induction b with
  | zero => rw [word,List.replicate_zero,List.nil_append,parse,value_bits _ _ Nat.lt_log2_self]
  | succ b ih =>
    unfold word at *
    rw [List.replicate_succ,List.cons_append,parse,ih]

def fast (a b : Nat) : Layout := ⟨0,a.log2+1,b+1⟩
def field (w : List Bool) := fast (parse w).1 (parse w).2
def initial (w : List Bool) := first (parse w).1 (parse w).2
def start (w : List Bool) := (field w).seed (parse w).1 (parse w).2

theorem fits (w : List Bool) :
    (parse w).1<2^(field w).width ∧ count (parse w).2≤(field w).capacity := by
  refine ⟨Nat.lt_log2_self,?_⟩
  unfold field fast count
  simp only
  omega

def encoder : Encoding where
  left := ⟨[true,false],by decide⟩
  right := ⟨[false],by decide⟩
  start w := (field w).left
  data w := List.ofFn fun i : Fin (field w).length =>
    start w ((field w).left+i.val)

private theorem leftRead (i : Nat) : encoder.left.read i=decide (i%2=0) := by
  have h : ∀ j : Fin 2, encoder.left.read j.val=decide (j.val=0) := by decide
  let j : Fin 2 := ⟨i%2,by omega⟩
  have e : encoder.left.read i=encoder.left.read j.val := by
    unfold Period.read
    congr 1
    exact Fin.ext (show i%2=(i%2)%2 by omega)
  rw [e,h]

private theorem rightRead (i : Nat) : encoder.right.read i=false := by
  have e : encoder.right.read i=encoder.right.read 0 := by
    unfold Period.read
    congr 1
    exact Fin.ext (show i%1=0%1 by omega)
  rw [e];rfl

theorem row (w : List Bool) : encoder.row w=start w := by
  have e : encoder.start w=(field w).left := rfl
  have a : (encoder.data w).length=(field w).length := by simp only [encoder,List.length_ofFn]
  funext j
  rw [Encoding.row]
  split
  · rename_i h
    rw [e] at h
    rw [leftRead,e,start,Layout.seed,Layout.west _ (fits w).1 (fits w).2 _ h,Wall.stripe]
    simp only [show ((field w).left-j-1).toNat%2=0 ↔ j%2=1 by unfold Layout.left at *;omega]
  rename_i p
  rw [e] at p ⊢
  dsimp only
  split
  · simp only [encoder,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (field w).left+↑(j-(field w).left).toNat=j by omega]
  rename_i r
  rw [rightRead,start,Layout.seed,Layout.east _ _ _ _ (by rw [a] at r;omega)]

def sim : Realizes code detector where
  Rel z x := ∃ c : Layout, c.Live z x
  finish := by rintro z x ⟨c,v⟩ e;exact v.finish e
  advance := by
    rintro z x ⟨c,v⟩ e
    obtain ⟨k,p,t,u⟩ := v.advance e
    exact ⟨k,p,⟨c,t⟩,u⟩

theorem install (w : List Bool) : sim.Rel (initial w) (encoder.row w) := by
  rw [row]
  exact ⟨field w,Layout.init _ _ (fits w).1 (fits w).2⟩

theorem pair (a b : Nat) :
    encoder.row (word a b)=(fast a b).seed a b ∧
    (Halts (step code) (stopped code) (first a b) ↔ detector.eventually (encoder.row (word a b))) ∧
    (∀ t, detector.fires (run (encoder.row (word a b)) t) ↔
      t=(fast a b).date (count b) ∧ b%2=0 ∧ a=0) := by
  have p := fits (word a b)
  have g := sim.correct (install (word a b))
  rw [field,parsed] at p
  rw [initial,parsed] at g
  refine ⟨by rw [row,start,field,parsed],g,?_⟩
  intro t
  rw [row,start,field,parsed]
  exact Layout.report a b p.1 p.2 t

end Rule30.Two.Feedback.Five.Watch
