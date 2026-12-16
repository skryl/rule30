import Rule30.TrackTerminalSafety

/-! The final write at command 34 leaves five old zeros and the
appendant 10000000. Before the next end test all thirteen symbols
are observed, producing twenty-five raw bits. -/
namespace Rule30.TrackTerminal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def period : View → Nat
  | .empty => 72
  | .raw => 140

def first : View → Nat
  | .empty => 66
  | .raw => 128

def record : Word :=
  [false,false,false,false,false,true,false,false,false,false,false,false,false]

def sample (v : View) := mark v++digits v record++mark v

def zeros : Nat → Word
  | 0 => []
  | n+1 => false::zeros n

def spin : Fin 8 → Nat → Fin 8
  | i,0 => i
  | i,n+1 => spin (i+1) n

def board (Q : Word) (i : Fin 8) (w : Word) : CTS.Config (Latch.table Q) := ⟨i,w⟩
def high (Q : Word) (i : Fin 8) (r : Nat) := board Q i (true::zeros r)

theorem lows (Q w : Word) (v : View) (n : Nat) (i : Fin 8) :
    trace v (board Q i (zeros n++w)) n=digits v (zeros n) ∧
    iterateSource CTS.next (board Q i (zeros n++w)) n=board Q (spin i n) w := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (i+1)
    change (digit v false++[])++trace v (board Q (i+1) (zeros n++w)) n=
       digit v false++digits v (zeros n) ∧ _
    rw [List.append_nil,a]
    exact ⟨rfl,b⟩

def part (v : View) (r n : Nat) :=
  (digits v (true::zeros r)++mark v)++digits v (zeros n)

theorem stretch (Q : Word) (v : View) (i : Fin 8) (r n m : Nat)
    (d : written (high Q i r)≠[])
    (e : CTS.next (high Q i r)=board Q (i+1) (zeros n++true::zeros m)) :
    trace v (high Q i r) (n+1)=part v r n ∧
    iterateSource CTS.next (high Q i r) (n+1)=high Q (spin (i+1) n) m := by
  obtain ⟨a,b⟩ := lows Q (true::zeros m) v n (i+1)
  rw [trace,portion,if_neg d,iterateSource,e,a,b]
  exact ⟨rfl,rfl⟩

def block (v : View) :=
  part v 7 9++(part v 9 9++(part v 7 13++part v 5 5))

theorem cycle (Q : Word) (v : View) : trace v (Latch.seed Q) 40=block v := by
  have a : trace v (Latch.seed Q) 10=part v 7 9 ∧
      iterateSource CTS.next (Latch.seed Q) 10=high Q 2 9 :=
    stretch Q v 0 7 9 9 (by intro h;contradiction) rfl
  have b : trace v (high Q 2 9) 10=part v 9 9 ∧
      iterateSource CTS.next (high Q 2 9) 10=high Q 4 7 :=
    stretch Q v 2 9 9 7 (by intro h;contradiction) rfl
  have c : trace v (high Q 4 7) 14=part v 7 13 ∧
      iterateSource CTS.next (high Q 4 7) 14=high Q 2 5 :=
    stretch Q v 4 7 13 5 (by intro h;contradiction) rfl
  have d := stretch Q v 2 5 5 7 (by intro h;contradiction) rfl
  rw [show 40=10+(10+(14+6)) by rfl,trace_add,a.1,a.2,trace_add,b.1,b.2,
    trace_add,c.1,c.2,d.1]
  rfl

theorem extra (Q : Word) (v : View) : trace v (Latch.seed Q) 41=
    block v++(digits v (true::zeros 7)++mark v) := by
  rw [show 41=40+1 by rfl,trace_add,cycle,Latch.forty,trace,trace,List.append_nil]
  rfl

theorem exact_sample (Q : Word) (v : View) :
    ((trace v (Latch.seed Q) 41).drop (first v)).take (sample v).length=sample v := by
  rw [extra]
  cases v <;> rfl

theorem length (Q : Word) (v : View) : (trace v (Latch.seed Q) 40).length=period v := by
  rw [cycle]
  cases v <;> rfl

theorem check (Q : Word) (v : View) : Report v (trace v (Latch.seed Q) 41) (first v) := by
  rw [extra]
  cases v
  · exact ⟨⟨rfl,by intro e;contradiction⟩,⟨rfl,by intro e;contradiction⟩⟩
  exact ⟨⟨rfl,fun _ => rfl⟩,⟨rfl,fun _ => rfl⟩⟩

theorem repeated (Q : Word) (v : View) (k : Nat) :
    (trace v (Latch.seed Q) (40*k)).length=period v*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,trace_add,Latch.cycle,List.length_append,ih,length,Nat.mul_succ]

variable {Q w : Word} {H : Prop}

theorem recurring (g : Latch.Emitter Q w H) (h : H) (v : View) :
    ∃j b : Nat,∀k, Report v (trace v (Latch.initial Q w) (j+40*k+41)) (b+period v*k) := by
  obtain ⟨j,d⟩ := g.stable h
  refine ⟨j,(trace v (Latch.initial Q w) j).length+first v,?_⟩
  intro k
  rw [trace_add,(d k).1]
  have e : (trace v (Latch.initial Q w) (j+40*k)).length=
      (trace v (Latch.initial Q w) j).length+period v*k := by
    have f := (d 0).1
    rw [Nat.mul_zero,Nat.add_zero] at f
    rw [trace_add,f,List.length_append,repeated]
  rw [show (trace v (Latch.initial Q w) j).length+first v+period v*k=
      (trace v (Latch.initial Q w) (j+40*k)).length+first v by omega]
  exact (check Q v).right _

theorem detects (g : Latch.Emitter Q w H) (v : View) (r : Nat) :
    (∃n i, r≤i ∧ Report v (trace v (Latch.initial Q w) n) i) ↔ H := by
  constructor
  · rintro ⟨n,i,_,d⟩
    exact sound g v n i d
  intro h
  obtain ⟨j,b,d⟩ := recurring g h v
  refine ⟨_,_,?_,d r⟩
  have : 0<period v := by cases v <;> decide
  exact Nat.le_trans (Nat.le_mul_of_pos_left r this) (Nat.le_add_left _ _)

end Rule30.TrackTerminal
