import Rule30.DoubleRelayGuardBatch

/-!
An all-tick stationary receiver after a finite list of conditional
decrements. The packet begins farther east by three sites per
digit and three per operand. The total offset is independent of
every enable bit, borrow, packet outcome and register value.
-/
namespace Rule30.Two.Feedback.Five.OutPort
open Control Recurrent Routing.Op
open Wall (place stripe)

def initial (ds : List Batch) (d : Device) (k : Nat) (s : State) : Row := fun i =>
  if i<0 then compile ds (d.strip k) i else if i<8 then (packet s).testBit i.toNat else false

def center (ds : List Batch) (x : Row) : Row := fun i => x (i-drift ds)
def core (ds : List Batch) (d : Device) (k : Nat) (s : State) :=
  center ds (initial ds d k s)
def size (ds : List Batch) (d : Device) (k : Nat) := Handoff.span (cost ds) d+k
def placed (ds : List Batch) (d : Device) (k : Nat) (s : State) :=
  place (core ds d k s) (size ds d k)

def delay (ds : List Batch) (d : Device) := Handoff.delay (cost ds) d
def board (ds : List Batch) (d : Device) (s : State) := placed ds d (delay ds d) s
def date (ds : List Batch) (d : Device) := Handoff.date (cost ds) d
def start (ds : List Batch) (d : Device) (k : Nat) : Int := 6*↑(size ds d k)+drift ds

theorem ready (ds : List Batch) (d : Device) (k : Nat) (s : State) :
    Held (initial ds d k s) (compile ds (d.strip k)) s := by
  refine ⟨fun i hi => if_pos hi,?_⟩
  intro i hi
  rw [initial,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem aligned (ds : List Batch) (x : Row) : frame (center ds x) (cost ds)=finalRow ds x := by
  funext i
  unfold frame center finalRow
  rw [translate]

theorem live (ds : List Batch) (d : Device) (k : Nat) (s : State) :
    Trace ds (initial ds d k s) s ∧
    d.Live (frame (core ds d k s) (cost ds)) (Seal.tape (Line.clock k stripe)) (exec ds s) := by
  rw [core,aligned]
  exact chain (ready _ _ _ _)

theorem physical (ds : List Batch) (d : Device) (k : Nat) (s : State) (t : Nat) (i : Int) :
    run (placed ds d k s) t (i+start ds d k)=run (initial ds d k s) t i := by
  unfold placed place core center
  rw [show (fun j : Int => initial ds d k s (j-6*↑(size ds d k)-↑(drift ds)))=(fun j => initial ds d k s (j-start ds d k)) by funext j;rw [Int.sub_sub,start],translate]
  congr 1;unfold start;omega

theorem pulse (ds : List Batch) (d : Device) (s : State) (t : Nat) :
    detector.fires (run (board ds d s) t) ↔
      t=date ds d ∧ d.action (exec ds s)=0 :=
  Handoff.pulse (m:=cost ds) (live ds d (delay ds d) s).2 t

def Clear (ds : List Batch) (d : Device) (k : Nat) :=
  Guard.Clear (core ds d k 0) (Handoff.span (cost ds) d) k ∧ k%8=0

theorem clear (ds : List Batch) (d : Device) : Clear ds d (delay ds d) :=
  ⟨Handoff.guarded (m:=cost ds) (live ds d (delay ds d) 0).2,by unfold delay Handoff.delay;omega⟩

theorem pulseAt {ds : List Batch} {d : Device} {k : Nat} (g : Clear ds d k)
    (s : State) (t : Nat) :
    detector.fires (run (placed ds d k s) t) ↔ t=13*size ds d k+4 ∧ d.action (exec ds s)=0 := by
  let n := Handoff.span (cost ds) d
  by_cases e : t<13*n
  · have f : LeftEq (core ds d k s) (core ds d k 0) := by
      intro i hi
      rw [core,core,center,center,initial,initial,if_pos (by omega),if_pos (by omega)]
    exact iff_of_false (g.1.silent f (Nat.le_of_lt e)) (by unfold size;unfold n at e;omega)
  have q := Seal.transfer (d.run (live ds d k s).2)
  rw [← frame_add,← frame_add,show cost ds+(d.tape.length+106)=n by
    unfold n Handoff.span Device.turns Device.cost;omega] at q
  have h : run (placed ds d k s) (13*n)=place (frame (core ds d k s) n) k := by
    funext i
    unfold placed place frame size
    rw [translate]
    congr 1;unfold n;omega
  rw [show t=13*n+(t-13*n) by omega,run_add,h,Five.finish q g.2]
  exact and_congr (by unfold size;unfold n at *;omega) (by simp)

theorem exterior (ds : List Batch) (d : Device) (s : State) :
    Pad.Fixed (core ds d (delay ds d) s) (size ds d (delay ds d)) ∧
    ∀ i : Int, ↑(drift ds)+8≤i → core ds d (delay ds d) s i=false := by
  refine ⟨Handoff.exterior (m:=cost ds) (live ds d (delay ds d) s).2,?_⟩
  intro i hi;rw [core,center,initial,if_neg (by omega),if_neg (by omega)]

private theorem packetSite (ds : List Batch) (d : Device) (k : Nat) (i : Int) :
    initial ds d k 4 i≠initial ds d k 3 i ↔ i=7 := by
  unfold initial
  split
  · simp;omega
  split
  · have f (j : Fin 8) : ((packet 4).testBit j.val≠(packet 3).testBit j.val ↔ j.val=7) :=
      by decide +revert +kernel
    apply (f ⟨i.toNat,by omega⟩).trans
    change i.toNat=7 ↔ i=7;omega
  simp;omega

theorem oneSite (ds : List Batch) (d : Device) (k : Nat) (i : Int) :
    placed ds d k 4 i≠placed ds d k 3 i ↔ i=start ds d k+7 := by
  unfold placed place core center start
  rw [packetSite]
  omega

end Rule30.Two.Feedback.Five.OutPort
