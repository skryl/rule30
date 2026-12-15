import Rule30.TwoColumnTwinCount

/-!
An executable finite compiler. When an explicit cutoff is available,
only the requested source stages enter the calculation. There is no
need to construct the infinite schedule even for random bit access.
-/
namespace Rule30.Two.Column.Path
open Ray (Table State)
variable {m : Nat} (p : Table m) (s : State m) (b k : Nat)

def prepare :=
  let u := slots s.pc b k
  bits (fun t => ((u[t/13]?.join).elim idle (trial p s)).bit (t%13)) (13*u.length)

theorem prepared : prepare p s b k=code p s b (count s.pc b k) := by
  simp only [prepare,code,bits,count]
  apply List.map_congr_left
  intro t g
  have l := List.mem_range.mp g
  rw [wire,input,stable s.pc b (h:=k) (k:=t/13) (by unfold count;omega)]

theorem installed :
    Stream.encode.row (prepare p s b k)=initial p s b ↔ complete s.pc b k := by
  rw [prepared,cut]

theorem launch_cut (g : covers s b) (z : complete s.pc b k) :
    (simulation p).Rel s (Stream.encode.row (prepare p s b k)) ∧
    (Halts (step p) (stopped p) s ↔ detector.eventually (Stream.encode.row (prepare p s b k))) ∧
    ∀ i j, detector.fires (run (Stream.encode.row (prepare p s b k)) i) →
      detector.fires (run (Stream.encode.row (prepare p s b k)) j) → i=j := by
  rw [(installed _ _ _ _).mpr z]
  exact ⟨launch p _ g,any p s b g,fun _ _ => unique p s b⟩

theorem space :
    (Stream.encode.data (prepare p s b k)).length=52*count s.pc b k+1 := by
  simp only [prepare,bits,List.length_map,List.length_range,Stream.encode,List.length_ofFn,count]
  omega

namespace Twin
variable (u : Table 1) (c : State 1)

def program (u : Table 1) (c : State 1) := prepare u c (capacity c) (capacity c+1)

theorem start : (simulation u).Rel c (Stream.encode.row (program u c)) :=
  (launch_cut u c _ _ (fits c) (cutoff _ _)).1

theorem correct :
    Halts (step u) (stopped u) c ↔ detector.eventually (Stream.encode.row (program u c)) :=
  (simulation u).correct (start u c)

theorem single (i j : Nat) (a : detector.fires (run (Stream.encode.row (program u c)) i))
    (g : detector.fires (run (Stream.encode.row (program u c)) j)) : i=j :=
  (launch_cut u c _ _ (fits c) (cutoff _ _)).2.2 _ _ a g

theorem linear : (Stream.encode.data (program u c)).length=156*capacity c+313 := by
  have e : 2≤capacity c := by
    rw [capacity,Nat.pow_succ]
    have : 0<2^(max c.x c.y).log2 := Nat.two_pow_pos _
    omega
  rw [program,space,size _ e]
  omega

end Twin
end Rule30.Two.Column.Path
