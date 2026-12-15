import Rule30.DoubleRelayTwiceRoute

/-! One fixed detector recognizes shortage in the second bank.
A one-cell intervention at any source digit changes the second
bank request and can change the detector on that same installation. -/
namespace Rule30.Two.Feedback.Five.Twice
open Control Recurrent

def bell := Device.map (fun s => if failed s then 0 else 1)
def target (k l : Nat) := bell.strip (Handoff.delay (turns k l) bell)
def date (k l : Nat) := Handoff.date (turns k l) bell
def size (k l : Nat) := Handoff.span (turns k l) bell + Handoff.delay (turns k l) bell
def base (a k b l : Nat) := Dense.load (tape a k) (arm b l (target k l))

def seed (a k b l : Nat) : Row := fun i =>
  if i<0 then base a k b l i else if i<8 then (packet (flags true true)).testBit i.toNat else false

def board (a k b l : Nat) := Handoff.board (turns k l) bell (seed a k b l)

variable {a k b l i : Nat}

theorem start (a k b l : Nat) :
    Bank (seed a k b l) a k (arm b l (target k l)) true true := by
  refine ⟨fun i hi => if_pos hi,?_⟩
  intro j hj
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (j:Int).toNat=j by omega]

theorem live (fa : a<2^k) (pos : 0<k) (fb : b<2^l) :
    Trace (seed a k b l) a k b l (target k l) := process (start a k b l) fa pos fb

theorem accepted (s : State) : bell.action s=0 ↔ failed s=true := by
  rw [bell,Device.apply_map]
  cases failed s <;> decide

theorem pulse (fa : a<2^k) (pos : 0<k) (fb : b<2^l) (t : Nat) :
    detector.fires (run (board a k b l) t) ↔ t=date k l ∧ b<paid a := by
  have r : bell.Live (frame (seed a k b l) (turns k l)) (Handoff.endTape (turns k l) bell)
      (result b l (due a) (again a)) := (live fa pos fb).packetY
  rw [board,Handoff.pulse r,accepted,shortage];rfl

theorem exterior (fa : a<2^k) (pos : 0<k) (fb : b<2^l) :
    Pad.Fixed (seed a k b l) (size k l) ∧ ∀ j≥8, seed a k b l j=false := by
  have r : bell.Live (frame (seed a k b l) (turns k l)) (Handoff.endTape (turns k l) bell)
      (result b l (due a) (again a)) := (live fa pos fb).packetY
  refine ⟨Handoff.exterior r,?_⟩
  intro j hj
  rw [seed,if_neg (by omega),if_neg (by omega)]

def source (k b l i : Nat) := switched (seed 1 k b l) i
def changed (k b l i : Nat) :=
  toggle (run (board 1 k b l) (tick i)) (6*↑(size k l)+site i)
def rerouted (k b l i : Nat) :=
  select (Handoff.arrival (12*k) (tick i) (source k b l i))

theorem position (k b l i : Nat) :
    changed k b l i=Handoff.board (turns k l) bell (source k b l i) := by
  funext j
  unfold changed board Handoff.board Wall.place source switched toggle size
  rw [translate]
  split <;> split <;> first | rfl | omega

private theorem arrive (h : i<k) (b l : Nat) :
    Handoff.arrival (turns k l) (tick i) (source k b l i)=visit (rerouted k b l i) l := by
  funext j
  rw [rerouted,visit,select,←frame_add,frame]
  unfold Handoff.arrival
  rw [translate,←run_add,turns,tick]
  congr 1 <;> omega

theorem redirect (h : i<k) (fb : b<2^l) :
    let x := visit (seed 1 k b l) i
    let y := rerouted k b l i
    middle x=false ∧ closed x=true ∧ Ruler.frame (change x true) 1 18=false ∧
    Bank y b l (target k l) true true ∧ sample read y l=b ∧
    natural (sample closed y l) (result b l true true)=b-2 ∧
    Held (Handoff.arrival (turns k l) (tick i) (source k b l i)) (target k l)
      (result b l true true) := by
  obtain ⟨m,r,z,t⟩ := pivot (start 1 k b l) h
  have s : Bank (rerouted k b l i) b l (target k l) true true := enabled t rfl
  obtain ⟨o,_,f,g⟩ := s.twice fb
  dsimp only
  rw [arrive h]
  exact ⟨m,r,z,s,o,by rw [f,settle];rfl,g⟩

theorem oneFits (pos : 0<k) : 1<2^k := by
  cases k with
  | zero => omega
  | succ k => rw [Nat.pow_succ];have := Nat.pow_pos (n:=k) (by decide : 0<2);omega

theorem editedPulse (h : i<k) (fb : b<2^l) (t : Nat) :
    detector.fires (run (changed k b l i) t) ↔ tick i+t=date k l ∧ b<2 := by
  have pos : 0<k := by omega
  let m := turns k l
  have ordinary : bell.Live (frame (seed 1 k b l) m) (Handoff.endTape m bell)
      (result b l (due 1) (again 1)) := (live (oneFits pos) pos fb).packetY
  have edited : bell.Live (Handoff.arrival m (tick i) (source k b l i)) (Handoff.endTape m bell)
      (result b l true true) := (redirect h fb).2.2.2.2.2.2
  have same (j : Int) (hj : j< -(tick i:Int)) : source k b l i j=run (seed 1 k b l) (tick i) j := by
    rw [source,switched,toggle,if_neg (by have := liveSite i;omega)]
  have bound : tick i≤13*m := by unfold tick m turns;omega
  rw [position,Handoff.resumed (Handoff.guarded ordinary) bound same edited,accepted]
  exact and_congr Iff.rfl (shortage 2 b l)

/-- On exactly the same board with X=Y=1, the ordinary run never
fires. Flipping any source middle bit gives the same unique date. -/
theorem contrast (h : i<k) (positive : 0<l) (t : Nat) :
    ¬detector.fires (run (board 1 k 1 l) t) ∧
    (detector.fires (run (changed k 1 l i) t) ↔ tick i+t=date k l) := by
  have pos : 0<k := by omega
  rw [pulse (oneFits pos) pos (oneFits positive),editedPulse h (oneFits positive)]
  simp [paid];omega

end Rule30.Two.Feedback.Five.Twice
