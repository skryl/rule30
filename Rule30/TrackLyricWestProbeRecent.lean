import Rule30.TrackLyricWestProbeWindow

/-! Reconstruct only from the last R+1 pairs, ignoring all older
meter entries. At a visit the receiver needs the end address n and
this finite word. It does not receive the absolute launch date. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1400

def recent (f : Nat → Pair) (t r : Nat) (i : Nat) :=
  if i≤r then f (t-r+i) else blank
def number (p : CTS.Program) (n : Nat) (v : Nat → Pair) :=
  gauge p (prepare v (radius p n))
def slice (p : CTS.Program) (f : Nat → Pair) (t n : Nat) := recent f t (radius p n)
def receive (p : CTS.Program) (n : Nat) (v : Nat → Pair) :=
  read (number p n v)
def changeAt (p : CTS.Program) (n : Nat) (v : Nat → Pair) : Option (Nat × Nat) :=
  let h := number p n v
  (read h).map fun a =>
    (n+(Queue.production p (3*index h) a).length,gap p h a)

variable {p : CTS.Program} {w v : Word} {t k n r m : Nat} {x : Row} {f g : Nat → Pair} {b : Bool}

theorem previous (h : ∀j,j≤r → f j=g j) : record f r=record g r := by
  induction r with
  | zero => rw [record,record,h 0 (Nat.le_refl _)]
  | succ r ih => rw [record,record,ih (fun j l => h j (by omega)),h _ (Nat.le_refl _)]

theorem shifted (x : Row) (t r : Nat) :
    prepare (recent (signal x) t r) r=prepare (signal (run x (t-r))) r := by
  have y : ∀j,j≤r → recent (signal x) t r j=signal (run x (t-r)) j := by
    intro j l
    rw [recent,if_pos l,signal,signal,←run_add]
  rw [prepare,prepare,previous y]

theorem short (e : Center.Edge x (-↑m)) (a : r≤t) (l : t+m≤2*r) :
    (prepare (recent (signal x) t r) r).high=size t m := by
  have g : Center.Edge (run x (t-r)) (-↑(m+(t-r):Nat)) := by
    rw [show -(↑(m+(t-r):Nat):Int)=-↑m-↑(t-r:Nat) by omega]
    exact e.after _
  have u := streaming g (show m+(t-r)≤r by omega) 0
  rw [meter,Nat.add_zero] at u
  rw [shifted,u]
  change size r (m+(t-r))=size t m
  unfold size;omega

theorem readingAt (o : opening p w k t) (l : large p w k) :
    let n := Empty.tailAt p w k
    number p n (slice p (trace p w) t n)=Queue.body w+1+scale k (line p w k) := by
  obtain ⟨a,b⟩ := inside o l
  have u := (measured o).1
  have c := evenTick o
  have z : 2*size t (extent p w)-2=period p*(Queue.body w+1+scale k (line p w k)) := by
    have d : Queue.stamp p w=period p*(Queue.body w+1)+1 := by
      rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul];rfl
    rw [size,extent,Nat.mul_add (period p)]
    omega
  simp only [number,gauge,slice,trace,short (edge p w) (Nat.le_of_lt a) b,z,
    Nat.mul_div_cancel_left _ (positive p)]

theorem headAt (o : opening p w k t) (l : large p w k) :
    let n := Empty.tailAt p w k
    receive p n (slice p (trace p w) t n)=(line p w k).head? :=
  reading (readingAt o l)

theorem changeEmpty (o : opening p w k t) (l : large p w k) (e : line p w k=[]) :
    let n := Empty.tailAt p w k
    changeAt p n (slice p (trace p w) t n)=none := by
  simp only [changeAt,reading (readingAt o l),e];rfl

theorem changeWord (o : opening p w k t) (l : large p w k) (z : w≠[])
    (e : line p w k=b::v) :
    let n := Empty.tailAt p w k
    changeAt p n (slice p (trace p w) t n)=
      some (Empty.tailAt p w (k+1),period p*Queue.cost p (3*k) b v) := by
  have u := readingAt o l
  have g : Empty.expanded p w k := by unfold Empty.expanded;unfold large Empty.tailAt at l;omega
  have r := field u z g (by rw [e];simp)
  let h := number p (Empty.tailAt p w k) (slice p (trace p w) t (Empty.tailAt p w k))
  simp only [changeAt,reading u,e,List.head?_cons,decoded u]
  change some (Empty.tailAt p w k+(Queue.production p (3*k) b).length,gap p h b)=_
  have a : index h=k := decoded u
  have d : Empty.width h=k+(line p w k).length := r
  simp only [gap,d,a,Empty.tailAt,Station.command e,e,List.length_append,List.length_cons,
    Queue.cost,Queue.limit]
  rw [show 3*k+3+3*v.length=3*(k+(v.length+1)) by omega,Nat.pow_mul,
    show k+(v.length+1)+(Queue.production p (3*k) b).length=
      k+1+(v.length+(Queue.production p (3*k) b).length) by omega]

end Rule30.TrackLyric.West.Probe
