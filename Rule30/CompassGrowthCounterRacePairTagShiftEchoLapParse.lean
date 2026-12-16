import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapParallel

/-!
A parser for the ordinary cyclic tag input. The length counts
pairs and the terminal mark. The number of leading C letters
determines the spacing of the external observer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Parse

def pairs (w : Tape) := w.length/12
def size (w : Tape) := (2*pairs w+Payload.Parse.index w+3)/13-1

variable {n m c j i k : Nat} {b : Bool} {v : Stream}

theorem drop (m : Nat) (v : Stream) (b : Bool) (i k : Nat) :
    (initial m b v i (k+1)).drop 12=initial m b v (i+1) k := by
  rw [initial,initialLeft,initialRight];repeat' split
  all_goals rfl

theorem leading (m : Nat) (v : Stream) (b : Bool) (i k : Nat) :
    Payload.Parse.leading k (initial m b v i k)=min k (m+1-i) := by
  induction k generalizing i with
  | zero => simp [Payload.Parse.leading]
  | succ k ih =>
    rw [Payload.Parse.leading,drop,ih,initial,initialLeft]
    split
    · rw [show (C (v i)++(initialRight m i++initial m b v (i+1) k)).head?.getD true=false
        by rfl,if_neg (by decide)]
      omega
    rw [show (A++(initialRight m i++initial m b v (i+1) k)).head?.getD true=true
      by rfl,if_pos rfl]
    omega

theorem value (v : Stream) (b : Bool) (l : j<k) (h : i+j≤m) :
    (initial m b v i k)[12*j+5]?.getD false=v (i+j) := by
  induction j generalizing i k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [initial,initialLeft,if_pos (by omega)];rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have p := ih (i:=i+1) (k:=k) (by omega) (by omega)
      rw [←drop m v b i k,List.getElem?_drop,show 12+(12*j+5)=12*(j+1)+5 by omega,
        show i+1+j=i+(j+1) by omega] at p
      exact p

theorem coordinates (a : room n (m+1) c) (b : Bool) (v : Stream) :
    let w := input c m b v
    size w=n ∧ Payload.Parse.index w=m ∧ pairs w=c ∧ Payload.Parse.mark w=b := by
  dsimp only
  have e : (input c m b v).length=12*c+b.toNat := initial_width ..
  unfold room block at a
  have x : (input c m b v).length/12=c := by rw [e];cases b <;> simp <;> omega
  have p : Payload.Parse.index (input c m b v)=m := by
    rw [Payload.Parse.index,x,input,leading];omega
  refine ⟨?_,p,x,?_⟩
  · rw [size,p,pairs,x];omega
  rw [Payload.Parse.mark,e]
  cases b <;> simp

theorem bits (a : room n (m+1) c) (b : Bool) (v : Stream) (l : j≤m) :
    Payload.Parse.data (input c m b v) j=v j := by
  rw [Payload.Parse.data,(coordinates a b v).2.1,if_pos l]
  unfold room at a
  have e := value (k:=c) (i:=0) (j:=j) (m:=m) v b (by omega) (by omega)
  rw [Nat.zero_add] at e
  exact e

theorem unchanged {u : Stream} (h : ∀j≤m,u j=v j) (b : Bool) (i k : Nat) :
    initial m b u i k=initial m b v i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [initial,initial,ih,initialLeft,initialLeft]
    split
    · rename_i a;rw [h i a]
    rfl

theorem roundtrip (a : room n (m+1) c) (b : Bool) (v : Stream) :
    input c m b (Payload.Parse.data (input c m b v))=input c m b v :=
  unchanged (fun _ h => bits a b v h) _ _ _


end Parse

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
