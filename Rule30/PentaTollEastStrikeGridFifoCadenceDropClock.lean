import Rule30.PentaTollEastStrikeGridFifoCadenceDropPath

/-! Synchronization after any unknown delay. Each desired alignment
of the receiver is met infinitely often by the same fixed address
function. The two observed marks need not be consecutive. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1400

theorem window (m t i : Nat) (u : 0<m) (e : t+4=pause m) (b : i<8) :
    depth (t+i)=if i<4 then m-1 else m := by
  have a := inside m
  have v := spaced m
  split
  · cases m with
    | zero => omega
    | succ m =>
      have := spaced m
      rw [Nat.add_sub_cancel]
      exact current _ _ (by omega) (by omega)
  exact current _ _ (by omega) (by omega)

theorem revisit (y : Row) (blank : ∀i : Int,0<i → y i=false) (d p t : Nat)
    (h : d<p) :
    run y (2^p+t) (↑(2^p+t:Nat)-↑d)=run y t ((t:Int)-↑d) := by
  have w := Cascade.prefix_period y 0 blank p t d (by omega)
  rw [Nat.add_comm] at w
  simpa only [Cascade.frame,Int.zero_add] using w

theorem sample (x : Row) (h m t i : Nat) (blank : ∀j : Int,0<j → Glide.translated x h j=false)
    (u : 0<m) (e : t+4=pause m) (a : m=phase m+h+70) (b : i<8) :
    trace (Glide.translated x h) (t+i)=
      Ruler.frame (run x (phase m)) (7+i) (ray i) := by
  let d := depth (t+i)
  have q : d<power m := by
    unfold d
    rw [window _ _ _ u e b,power]
    split <;> omega
  have w : t+i=2^power m+(phase m+(7+i)) := by
    rw [pause,base] at e
    omega
  change run (Glide.translated x h) (t+i) (-↑d+↑(t+i:Nat))=_
  rw [show -↑d+↑(t+i:Nat)=(↑(t+i:Nat):Int)-↑d by omega,w,
    revisit _ blank _ _ _ q,Glide.moved,Ruler.frame,←run_add]
  congr 1
  unfold d
  rw [window _ _ _ u e b,ray]
  split <;> omega

def witness (q h : Nat) := 2^q+(h+70)
def mark (m : Nat) := pause m-4

theorem occurs {x : Row} (g : initial gate x) (h q : Nat)
    (blank : ∀j : Int,0<j → Glide.translated x h j=false)
    (l : 19≤q) (b : h+70<2^q) :
    seen (trace (Glide.translated x h)) (mark (witness q h)) := by
  let m := witness q h
  have a : phase m=2^q := by rw [phase,show m.log2=q from logarithm b]
  have u : 0<m := by unfold m witness;omega
  have e : mark m+4=pause m := by have := inside m;unfold mark;omega
  have p : phase m=524288*2^(q-19) := by
    rw [a,show (524288:Nat)=2^19 by decide,←Nat.pow_add,Nat.add_sub_of_le l]
  intro i r
  rw [sample x h m _ i blank u e (by rw [a];unfold m witness;omega) r,p]
  exact real g _ _ r

theorem later {x : Row} (g : initial gate x) (h cut : Nat)
    (blank : ∀j : Int,0<j → Glide.translated x h j=false) :
    ∃t,cut<t ∧ seen (trace (Glide.translated x h)) t := by
  let q := h+cut+71
  have a : q<2^q := Nat.lt_two_pow_self
  refine ⟨_,?_,occurs g h q blank (by unfold q;omega) (by unfold q at *;omega)⟩
  have := inside (witness q h)
  unfold mark
  unfold witness q at *
  omega

def spotted (v : Word) (a : Nat) :=
  decide (a+8≤v.length) && ((List.range 8).all fun i => play v (a+i)==word i)

def start (a b : Nat) := pause (depth (2*(b-a)))-(b+4)

theorem matchAt (f : Bits) (cut n a : Nat) :
    spotted (segment f cut n) a=true ↔ a+8≤n ∧ seen f (cut+a) := by
  simp only [spotted,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq,segmentLength]
  constructor
  · rintro ⟨l,g⟩
    refine ⟨l,?_⟩
    intro i b
    have e := g i b
    rw [segment,played _ _ _ (by omega)] at e
    rwa [Nat.add_assoc]
  rintro ⟨l,g⟩
  exact ⟨l,fun i b => by rw [segment,played _ _ _ (by omega),←Nat.add_assoc];exact g i b⟩

theorem origin {x : Row} {cut n a b : Nat} (g : a<b)
    (l : spotted (segment (trace x) cut n) a=true)
    (r : spotted (segment (trace x) cut n) b=true) : start a b=cut := by
  obtain ⟨i,_,u⟩ := forced x _ ((matchAt _ _ _ _).mp l).2
  obtain ⟨j,_,v⟩ := forced x _ ((matchAt _ _ _ _).mp r).2
  have p : i<j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact h
    · subst i;omega
    have := far h
    omega
  have := far p
  have := spaced j
  rw [start,current _ j (by omega) (by omega)]
  omega

theorem pair {x : Row} (g : initial gate x) (h cut : Nat)
    (blank : ∀j : Int,0<j → Glide.translated x h j=false) :
    ∃i j k,i<j ∧ ∀n,k≤n → j<n ∧ spotted (segment (trace (Glide.translated x h)) cut n) i=true ∧
      spotted (segment (trace (Glide.translated x h)) cut n) j=true := by
  obtain ⟨r,b,f⟩ := later g h cut blank
  obtain ⟨s,e,z⟩ := later g h r blank
  refine ⟨r-cut,s-cut,s+8,by omega,?_⟩
  intro n l
  rw [matchAt,matchAt,Nat.add_sub_of_le (show cut≤r by omega),
    Nat.add_sub_of_le (show cut≤s by omega)]
  exact ⟨by omega,⟨by omega,f⟩,by omega,z⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
