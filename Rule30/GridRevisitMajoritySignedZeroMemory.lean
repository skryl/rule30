import Rule30.GridRevisitMajoritySignedZeroDrive

/-!
Reading the full memory at successive two-slot dates. Once the
comparison is emitted, the word actually selected acts on the
whole current memory. A one-bit intervention selects the other
word without changing any of the memory.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Field.Crystal
open Layout (slots)
open HiddenTile.Fir (view view_run)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

def memory (x : Row) (j : Nat) : Tape :=
  fun k=>Rule30.run x (24*j) (24*↑j-2-↑k)

def depth (p : List Op) : Int := ↑(Script.port p.length)+1
def cut (x : Row) (q : Int) : Tape := fun k=>x (q-↑k)

variable {p : List Op} {u : Input} {a v : Bool} {s : Tape} {x : Row} {q : Int} {j : Nat}

private theorem unfoldCut (l : ∀i,q<i → x i=false) :
    x=view (RingScan.row (cut x q)) (-q) := by
  funext i
  rw [HiddenTile.Fir.view,RingScan.row]
  split
  · exact l _ (by omega)
  rw [cut]
  congr 1
  omega

theorem scan (x : Row) (l : ∀i,depth p<i → x i=false) (j : Nat) :
    memory x j=drop (steps (cut x (depth p)) (24*j)) (Script.port p.length+3) := by
  funext k
  have r := congrFun (run_eq (cut x (depth p)) (24*j)) (Script.port p.length+3+k)
  rw [atTime,Cascade.frame] at r
  rw [memory,drop,←r]
  conv => lhs;rw [unfoldCut l,view_run,HiddenTile.Fir.view]
  congr 1
  unfold depth
  omega

private theorem ahead (p : List Op) (u : Input) (a v : Bool) (s : Tape) (i : Int)
    (l : depth p<i) : startAt p u a v s i=false := by
  have g := Script.size p.length
  have d : ∀j,↑(Script.center p.length)<j → board p u a v s j=false :=
    fun j q=>by rw [front _ _ _ _ _ _ (by omega),Script.outside _ _ _ (.inr q)]
  unfold depth at l
  have f := Cascade.ahead _ _ d (turnTime p 0) (↑(Script.center p.length)+↑(turnTime p 0)-i)
      (by unfold turnTime;omega)
  rw [Cascade.frame,show (↑(Script.center p.length):Int)+↑(turnTime p 0)-
      (↑(Script.center p.length)+↑(turnTime p 0)-i)=i by omega] at f
  exact f

theorem read (h : Safe p u 0) (g : ∀i,-1≤i → x i=startAt p u a v s i)
    (l : 2*j≤slots p u) :
    memory x j=Dial.applyAt (source a) j (memory x 0) := by
  have b : ∀i,depth p<i → x i=false := fun i d=>(g i (by unfold depth at d;omega)).trans (ahead p u a v s i d)
  rw [scan x b j,scan x b 0]
  apply count (p:=p) (u:=u) (v:=v) h _ l
  intro k e
  have t := Script.size p.length
  rw [cut,g _ (by unfold depth;omega),startAt,atSlot,
    show depth p-↑k=(↑(Script.center p.length):Int)+↑(turnTime p 0)-↑k by unfold depth turnTime;omega,
    ray h _ _ _ _ (by omega)]
  rfl

theorem selected (h : Safe p u 0) (a v : Bool) (s : Tape) (l : 2*j≤slots p u) :
    let x := startAt p u a v s
    memory x j=Dial.applyAt (source a) j (memory x 0) ∧
    memory (invert x) j=Dial.applyAt (source (!a)) j (memory x 0) := by
  have f : memory (invert (startAt p u a v s)) 0=memory (startAt p u a v s) 0 := by
    funext k
    simp (disch := omega) only [memory,Nat.mul_zero,Rule30.run,invert,HiddenTile.Relay.put,if_neg]
  exact ⟨read h (fun _ _=>rfl) l,(read h (fun _ b=>changed h a v s _ (by omega)) l).trans
    (congrArg _ f)⟩

end Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
