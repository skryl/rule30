import Rule30.DoubleRelayFreshPairKey

/-!
The last key of a physical complement or exchange pass has the
same raw intervention. Either transition can be used without any
restriction on the incoming station label.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
open Two.Feedback Recurrent Control Rule30.Packet
set_option Elab.async false

def op (e : Bool) := if e then exchange else mix true
def lead (e : Bool) : Five.Maps.Program := if e then [0,3,2,3] else [0,2,0,2]
def invertFirst (q : State) : State := [0,2,1,4,3][q.val]!
def lastInput (e : Bool) (q : State) := Five.Maps.eval (lead e) (label q)

theorem inverted (z : Bits) : invertFirst (pack z)=pack (invert true z) := by
  cases z;decide +revert +kernel

theorem decoded (e : Bool) (q : State) :
    result e (lastInput e q)=encode (invertFirst (op e q)) := by decide +revert +kernel

set_option maxHeartbeats 2000000 in
theorem compiled (e : Bool) :
    Five.Maps.compile (fun s => encode (op e (label s)))=lead e++[key e] := by
  decide +revert +kernel

private theorem keys (u : Five.Maps.Program) (y : Row) :
    Dense.load (Five.Device.keys u).tape y=Five.Maps.load u y := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    rw [Five.Device.keys,Five.Device.seq,Five.Device.tape_append,ih]
    rfl

private theorem moveRow (x : Row) (j : Int) (n : Nat) :
    run (shift x j) n=shift (run x n) j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [run,ih,Rule30.step,shift,shift,shift,shift,run,Rule30.step]
    congr 2 <;> omega

private theorem positioned (x : Row) :
    run (frame (frame (port x 41) 8) 1) 9=shift (run x 659) (-302) := by
  rw [←Recurrent.frame_add,at533,Three.Cards.recurrent_after,Three.Cards.run_after,
    Five.Guarded.after_after,Five.Guarded.after_after]
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame,shift]
  apply congrArg (run x 659)
  omega

theorem changedPacket {x y : Row} {q : State} {e : Bool}
    (h : (table (op e)).device.Live (port x 41) y (label q)) :
    Has (shift (run (flip (run x 659)) 4) (-308)) 0 8
      (Five.packet (encode (invertFirst (op e q)))) := by
  rw [table,Five.Device.map,compiled] at h
  unfold Five.Device.Live at h
  rw [keys] at h
  have a : Five.Maps.Live (frame (port x 41) 8) [key e] y (lastInput e q) := by
    have g := Five.Maps.Live.execute (u:=lead e) (v:=[key e]) (y:=y) h
    rw [show 2*(lead e).length=8 by cases e <;> rfl] at g
    exact g
  have b := packet (e:=e) a
  have u (w : Row) : toggle (shift w (-302)) 1=shift (flip w) (-302) := by
    funext i
    simp only [toggle,shift,flip,show (i+ -302= -301)=(i=1) by apply propext;omega]
  rw [decoded,positioned,u,moveRow] at b
  intro j l
  rw [b _ l,shift,shift]
  congr 1
  omega

private theorem west (x : Row) (n : Nat) (j : Int) (l : j+n< -301) :
    run (flip x) n j=run x n j := by
  induction n generalizing j with
  | zero => rw [run,run,flip,toggle,if_neg (by omega)]
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem rewrite {x : Row} {q : State} {f : Flow.Commands} {i : Nat} {e : Bool}
    (h : Flow.Gate f i x q) (a : f i=op e) :
    Flow.Gate f (i+1) (run (flip (run x 6562)) 4) (invertFirst (op e q)) := by
  constructor
  · intro j hj
    rw [shift,west _ _ _ (by omega),←run_add]
    exact h.next.base j hj
  have g := h.arrival
  have v := Loop.released (p:=Flow.script f (i+1)) g.prepared g.2
  have d : Flow.script f (i+1)=table (op e) := by rw [Flow.script,Flow.operation,a]
  rw [d] at v
  rw [show 6562=5903+659 by decide,run_add]
  exact changedPacket v

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
