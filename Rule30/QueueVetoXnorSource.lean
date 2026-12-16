import Rule30.QueueVetoXnorFirst

/-! Equality of the two bits is equivalent to eventual singleton.
If both emit, the shifted second copy misses both halving passes.
If exactly one emits, the live invariant applies. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem shape {n : Nat} (l : 420≤n) :
    twice n=layer 127 121 ++ layer (n-122) 290 := by
  rw [twice,layer,layer,show n-122-290-6=n-418 by omega]
  simp only [show 127-121-6=0 by decide, show Z 0=[] by rfl, List.append_nil,
    List.append_assoc]

theorem clear {n : Nat} (l : 420≤n) : thin (thin (twice n))=Z ((n+8)/4) := by
  apply List.ext_getElem?
  intro i
  rw [thin_at,thin_at,shape l,List.getElem?_append,size (by decide),
    Z,List.getElem?_replicate]
  split
  · rw [atLayer (by decide),if_pos (by omega),decide_eq_false (by omega),
      if_pos (by omega)]
  rw [atLayer (by omega),decide_eq_false (by omega)]
  split <;> first | rw [if_pos (by omega)] | rw [if_neg (by omega)]

def Hits (w : Word) := ∃ i,((Latch.machine P).state (false,w) i).2.length=1

theorem reduce {w : Word} {p : Bool} {n t : Nat}
    (l : 0<n) (h : (Latch.machine P).state (false,w) t=(p,Z n)) : Hits w := by
  obtain ⟨j,g⟩ := Latch.converge P p n l
  exact ⟨t+j,by rw [Machine.advance,h,g];rfl⟩

theorem both (m : Nat) : Hits (input m true true) := by
  have l := long m
  have e : (twice (span m)).length=span m+5 := by
    rw [shape (by omega),List.length_append,size (by decide),size (by omega)]
    omega
  have g : (Latch.machine P).state (false,twice (span m)) 2=
      (true,Z ((span m+8)/4)) := by
    rw [Machine.state,Machine.state,Machine.state,Latch.halve,e,
      decide_eq_false (by omega : ¬(span m+5)%2=1),Latch.halve,thin_length,
      e,decide_eq_true (by omega : ((span m+5+1)/2)%2=1),clear (by omega)]
  apply reduce (p:=true) (n:=(span m+8)/4) (t:=3+2) (by omega)
  rw [Machine.advance,first]
  exact g

theorem singleton (m : Nat) (a b : Bool) : Hits (input m a b) ↔ a=b := by
  have p := count m
  have l := long m
  have e : 2^3<(input m a b).length := by rw [width];omega
  cases a <;> cases b
  · exact iff_of_true (reduce (p:=false) (n:=span m-5) (by omega) (first m false false)) rfl
  · have d := retain e (first m false true) (upper m)
    exact iff_of_false (by rintro ⟨i,z⟩;have := d i;omega) (by decide)
  · have d := retain e (first m true false) (lower m)
    exact iff_of_false (by rintro ⟨i,z⟩;have := d i;omega) (by decide)
  exact iff_of_true (both m) rfl

theorem source (m : Nat) (a b : Bool) : Latch.Emitter P (input m a b) (a=b) :=
  Latch.Edge.of_unit (by
    have f := width m a b
    have := count m
    intro e; rw [e,List.length_nil] at f;omega) (singleton m a b)

end Rule30.QueueVeto.Xnor
