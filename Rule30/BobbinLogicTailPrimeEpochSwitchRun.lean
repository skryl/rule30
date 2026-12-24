import Rule30.BobbinLogicTailPrimeEpochSwitchCode

/-!
Physical execution and retention. The same moving raw cells serve
on every command. The prefix equivalence includes all intervening
ticks, even when the 23-cell header has not yet returned.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit
open Ruler (frame)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def row (back : Bool) (s : Tape) := Cascade.board (load back s)
def time (j : Nat) := 12288*j
def data (back : Bool) (s : Tape) (t : Nat) : Tape :=
  fun i => frame (row back s) t (-↑(37+i:Nat))
def visit (back : Bool) (s : Tape) (j : Nat) := data back s (time j)
def state (back : Bool) (s : Tape) (j : Nat) := read (visit back s j)

variable {s u : Tape} {n : Nat}

theorem raw (back : Bool) (s : Tape) (t i : Nat) :
    data back s t i=Rule30.run (row back s) t (↑t-↑(37+i:Nat)) := by
  rw [data,Ruler.frame]
  congr 1
  omega

theorem layout (back : Bool) (s : Tape) :
    Three.East (row back s) 11 ∧
    (∀j : Nat,j<14 → row back s (-↑j)=(15981:Nat).testBit j) ∧
    (∀j : Nat,j<23 → row back s (-↑(14+j:Nat))=(header back).testBit j) ∧
    (∀j : Nat,row back s (-↑(37+j:Nat))=s j) := by
  refine ⟨Cascade.east _,Cascade.fixed _,?_,?_⟩
  · intro j l
    rw [row,Cascade.atZero,leading _ _ _ l]
  intro j
  rw [row,show 37+j=14+(23+j) by omega,Cascade.atZero]
  exact congrFun (extract back s) j

theorem start (back : Bool) (s : Tape) : visit back s 0=s := by
  funext j
  rw [visit,data,time,Nat.mul_zero,Ruler.origin]
  exact (layout back s).2.2.2 j

theorem launched (back : Bool) (s : Tape) (j : Nat) :
    visit back s j=drop (age (512*j) (load back s)) 23 := by
  rw [←Cascade.launched]
  funext i
  rw [visit,data,time,show 12288*j=24*(512*j) by omega,drop,Cascade.data,stateAt,
    drop,Three.western,show 37+i=14+(23+i) by omega]
  rfl

theorem restored (back : Bool) (s : Tape) (j : Nat) :
    Same 23 (age (512*j) (load back s)) (header back).testBit := by
  induction j with
  | zero => rw [Nat.mul_zero];exact leading _ _
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm,compose]
    exact (execute ih).1

theorem command (back : Bool) (s : Tape) (j : Nat) :
    state back s (j+1)=next back (state back s j) := by
  rw [state,state,launched,launched,Nat.mul_succ,Nat.add_comm (512*j),compose]
  exact (execute (restored back s j)).2.1

theorem next_bit (back : Bool) (s : Tape) (j : Nat) :
    visit back s (j+1) 7=(visit back s j 7 ^^ toggle back (state back s j)) := by
  simp only [state,launched,Nat.mul_succ,Nat.add_comm (512*j) 512,compose 512]
  exact (execute (restored back s j)).2.2

private theorem above (back : Bool) (h : Same n s u) :
    ∀z : Int, -↑(37+n:Nat)<z → row back s z=row back u z := by
  obtain ⟨a,b,c,d⟩ := layout back s
  obtain ⟨a',b',c',d'⟩ := layout back u
  intro z l
  by_cases p : 0<z
  · exact (a z p).trans (a' z p).symm
  by_cases q : -14<z
  · rw [show z= -↑(-z).toNat by omega,b _ (by omega),b' _ (by omega)]
  by_cases r : -37<z
  · rw [show z= -↑(14+(-z-14).toNat:Nat) by omega,c _ (by omega),c' _ (by omega)]
  rw [show z= -↑(37+(-z-37).toNat:Nat) by omega,d,d',h _ (by omega)]

/-- A raw register difference remains at its first differing ray.
    Later operands cannot erase or overwrite that distinction. -/
theorem retained (back : Bool) (s u : Tape) (t n : Nat) :
    Same n (data back s t) (data back u t) ↔ Same n s u := by
  constructor
  · induction n with
    | zero => intro _ j l;omega
    | succ n ih =>
      intro e j l
      have f := ih e.cut
      by_cases p : j=n
      · subst j
        apply Classical.byContradiction
        intro h
        have q : Rightmost (row back s) (row back u) (-↑(37+n:Nat)) := by
          refine ⟨?_,above back f⟩
          rw [(layout _ _).2.2.2,(layout _ _).2.2.2]
          exact h
        exact (Ruler.front q t).1 (e n (by omega))
      exact f _ (by omega)
  intro h j l
  exact Ruler.same (a:= -↑(37+n:Nat)+1) (fun z m => above back h z (by omega)) t _ (by omega)

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
