import Rule30.Quad.GliderPulseAddress
import Rule30.Quad.GliderFetchResume

/-! A diagnostic control restoration sends the gain card along its
other path. Track the waiting phase on every earlier tick as well. -/
namespace Rule30.Quad.Glider.Pulse
open Ruler Packet
open Tally (Card Stream Machine request rest phase)
open Table (Stable)

variable {x : Row} {s : Stream}

set_option maxRecDepth 20000 in
private theorem changed (h : Machine x 957 false s) (p : s 0=.probe false true) :
    between (request x 957) 0 920 ∧
    Machine (frame (request x 957) 920) (-1567) true (rest s 1) := by
  have a : Tally.Input x (-1567) false true := Tally.Input.ofPair
    (by rw [←p];exact h.bank.first) h.mark
  have w : Tally.put (frame x 1035) (-1567) false true=request x 957 := by
    have g : Courier.set (frame x 1035) (-1567+1145) false=frame x 1035 := by
      funext i
      rw [Courier.set]
      split
      next e => rw [e,a.held.1]
      rfl
    rw [Tally.put,g]
    rfl
  have t := Tally.reload a.before false true
  rw [w] at t
  obtain ⟨b,c⟩ := Tally.relayPass t
  have d : Stable (request x 957) (-1567) 44 920 := by
    intro i hi
    change Has _ _ _ (Tally.clock i)
    rw [Tally.clock_eq (s:=1035+i) (by omega),Tally.clock,show 44+(1035+i)=1079+i by omega]
    exact b i hi
  have l := h.step.quiet
  rw [p] at l
  have r := h.bank.tail.wait (Tally.phase_zero false) (t:=1035)
    (fun i hi => l i (Nat.lt_trans hi (by decide)))
  have f : Courier.Below (request x 957) (frame x 1035) (957-2524) := by
    intro i hi
    rw [request,Courier.set,if_neg (by omega)]
  have fresh (u : Nat) (le : u≤920) := (r.keep f).wait (by decide)
    (t:=u) (fun k hk => d k (by omega))
  refine ⟨?_,c,(fresh 920 (by decide)).align (by decide)⟩
  intro u _ g
  exact waiting (fresh u (by omega)) (by omega)

theorem switched (h : Machine x 957 false s) (p : s 0=.probe false true)
    (z : s 1=.gain) (w : s 2=probe) : first (request x 957) 4650 true := by
  obtain ⟨b,c⟩ := changed h p
  have u : Stage (request x 957) 920 (-1567) true (rest s 1) .gain := ⟨c,z⟩
  have a := gainQuiet u w (by decide)
  have f := finalProbe (q:=true) u.continue w (by decide)
  exact ⟨f.1,b.join (a.join f.2)⟩

private def shift (x : Row) (b : Int) : Row := fun i => x (i-b)

private theorem shifted (x : Row) (b : Int) (t : Nat) (k : Int) :
    frame (shift x b) t k=frame x t (k-b) := by
  induction t generalizing k with
  | zero => rw [origin,origin];rfl
  | succ t ih =>
    rw [add,add,Courier.tick,Courier.tick,ih,ih,ih,
      show k+1-b=k-b+1 by omega,show k+2-b=k-b+2 by omega]

private theorem translate {j b : Int} (h : Machine x j false s) (e : j+b=957) :
    Machine (shift x b) 957 false s := by
  constructor
  · intro i hi
    rw [shift,show 957+↑i-b=j+↑i by omega]
    exact h.mark _ hi
  intro k i hi
  rw [shift,show Tally.slot 957 k+↑i-b=Tally.slot j k+↑i by unfold Tally.slot;omega]
  exact h.bank k _ hi

theorem restored {w : Branch.Block} {i t : Nat} {r : Fetch.Record}
    (h : Fetch.Position w i r) (p : r.a=false) (q : r.b=true) (c : r.c=true) (d : r.d=true)
    (e : Tally.elapsed (Tally.program w) i=t) (loc : Fetch.startRay w i+↑t= -78) :
    first (Fetch.restore (Threshold.seed w) t) 4650 true := by
  have a := ((Threshold.machine w).run i).ready
  rw [e] at a
  let v := shift (frame (Threshold.top w) t) (↑(t+1035:Nat))
  have m : Machine v 957 false (Tally.deck (Tally.tail (Tally.program w) i)) :=
    translate a (by unfold Fetch.startRay at loc;omega)
  have b := switched m
    (by change (Tally.program w (i+0)).first=_;rw [Nat.add_zero,h.head,p,q];rfl)
    (by change (Tally.program w (i+0)).second=_;rw [Nat.add_zero,h.head];rfl)
    (by change (Tally.program w (i+1)).first=_;rw [h.next,c,d];rfl)
  have hi := Threshold.endSlot w.length
  have room := h.room
  have cols (k : Int) (g : -6419≤k) : request v 957 k=Fetch.restore (Threshold.seed w) t k := by
    rw [request,Fetch.restore,Courier.set,Courier.set,show (957:Int)-1380= -423 by decide]
    split
    · rfl
    unfold v
    rw [shifted,←add,←Threshold.high _ _ _ (by unfold Fetch.startRay at loc;omega),
      frame,Int.sub_add_cancel]
  have sameSite (s : Nat) (g : s≤4662) :
      run (request v 957) s (-1757)=run (Fetch.restore (Threshold.seed w) t) s (-1757) := by
    have y := Ruler.same (a:= -6419) cols s (-1757-↑s) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at y
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k
    rw [←sameSite _ (by omega)]
    exact b.1.1 k
  · rw [←sameSite _ (by omega)]
    exact b.1.2
  intro s l u z
  apply b.2 s l u
  intro k
  rw [sameSite _ (by omega)]
  exact z k

end Rule30.Quad.Glider.Pulse
