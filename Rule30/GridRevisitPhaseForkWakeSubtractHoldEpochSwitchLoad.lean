import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochSwitch

/-!
The stationary interface starts on a generated delay signal. Only the
nominal time determines the location and prehistory of the receiver.
The same receiver handles every wait length and both payloads.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Switch
open LampStop.Borrow.Toggle
open LampStop.Octave.Half.Band
open HiddenFollow.Phase (eff)
open HiddenTile
open HiddenTile.Restart (under ladder)
open Ruler (frame)
open Dense (pivot mark)
set_option maxRecDepth 3700
set_option maxHeartbeats 3500000

def before (t i : Nat) := Table.clock ((68-(t+43)%68)%68+i)
def shift (j : Int) (t : Nat) := pivot j+4+↑(mark t)
def mount (x : Row) (j : Int) (p t : Nat) (d : Bool) (y : Row) : Row := fun i =>
  if i< -4-↑(mark t) then under (before (mark t)) (-4) (mark t) (initial d y) i
  else Dense.mount x j p t (i+shift j t)

variable {x y : Row} {j : Int} {p t k : Nat} {c : Bool} {d : Bool}

theorem west (i : Int) (l : i< -4-↑(mark t)) :
    mount x j p t d y i=under (before (mark t)) (-4) (mark t) (initial d y) i := by
  rw [mount,if_pos l]

theorem east (i : Int) (l : j≤i+shift j t) :
    mount x j p t d y i=x (i+shift j t) := by
  rw [mount,if_neg (by unfold shift pivot at l;omega),Dense.east _ l]

theorem copied (n : Nat) (i : Int) (l : -4-↑(mark t)≤i) :
    frame (mount x j p t d y) n i=frame (Dense.mount x j p t) n (i+shift j t) := by
  let z : Row := fun a=>Dense.mount x j p t (a+shift j t)
  have e : ∀a : Int,-4-↑(mark t)≤a → mount x j p t d y a=z a := by
    intro a w
    rw [mount,if_neg (by omega)]
  rw [Ruler.same e _ _ l,frame,frame]
  unfold z
  rw [Stream.shift,show i+↑n+shift j t=i+shift j t+↑n by omega]

theorem idle (h : Fetch.Signal x j p (t+34*(8*k)) c) :
    Idle (before (mark t)) (mount x j p t d y) (-4-↑(mark t)) (date t k) := by
  intro n l
  obtain ⟨q,r,e⟩ := (Dense.mounted h).2.1 n l
  refine ⟨q,?_,?_⟩
  · intro i w
    rw [copied _ _ (by omega),show -4-↑(mark t)+↑i+shift j t=pivot j+↑i by unfold shift;omega]
    exact r i w
  rw [e,Dense.clock,before,Table.clock,Table.clock,
    show (Table.back (t+2438)+n)%68=((68-(mark t+43)%68)%68+n)%68 by
      unfold Table.back mark;omega]

theorem terminal (h : Fetch.Signal x j p (t+34*(8*k)) c) :
    Strip (run (mount x j p t d y) (date t k)) (-4+272*↑k)
      (Table.size false c c) (Table.detail false c c) := by
  intro i l
  rw [show -4+272*↑k+↑i=-4-↑(mark t)+↑i+↑(date t k) by unfold date;omega]
  change frame (mount x j p t d y) (date t k) (-4-↑(mark t)+↑i)=_
  rw [copied _ _ (by omega),show -4-↑(mark t)+↑i+shift j t=pivot j+↑i by unfold shift;omega]
  exact (Dense.mounted h).2.2 i l

theorem pressure (h : Fetch.Signal x j p (t+34*(8*k)) c) :
    Idle (drive (decide (0<k)) c) (run (mount x j p t d y) (mark t)) (-4) 17 := by
  intro n l
  by_cases a : 0<k
  · obtain ⟨q,s,e⟩ := idle (d:=d) (y:=y) h (mark t+n) (by unfold date;omega)
    refine ⟨q,?_,?_⟩
    · intro i w
      rw [frame,←run_add,show -4+↑i+↑n=-4-↑(mark t)+↑i+↑(mark t+n:Nat) by omega]
      exact s i w
    rw [e,before,drive,decide_eq_true a,if_pos rfl,Table.clock,Table.clock,
      show ((68-(mark t+43)%68)%68+(mark t+n))%68=(25+n)%68 by omega]
  have b : k=0 := by omega
  subst k
  have g := terminal (d:=d) (y:=y) h
  rw [date,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero] at g
  have v : Strip (run (mount x j p t d y) (mark t)) (-4)
      (First.pad.width+Table.size false c c) (First.pad.advance c 0) := by
    simpa only [First.pad,Pad.advance,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.add_zero] using g
  refine ⟨First.pad.advance c n,?_,rfl⟩
  intro i w
  have u : 36≤Table.size false c c := by cases c <;> decide
  exact First.pad.known v n i (by omega)

private theorem equivalent (q : Fin 4) (z : Nat → Bool) (i : Nat) :
    ladder q.val z (i+1)=ladder (eff q.val) z (i+1) := by
  induction i with
  | zero =>
    exact (by decide : ∀q : Fin 4, ∀b : Bool,
      HiddenTile.Station.prepend (q.val.testBit 0,q.val.testBit 1) b =
      HiddenTile.Station.prepend ((eff q.val).testBit 0,(eff q.val).testBit 1) b) q (z 0)
  | succ i ih => rw [ladder,ih];rfl

theorem restore {u : Clock} {m : Nat}
    (a : ∀i,i<j-↑m → x i=under u j m y i) (g : Idle u x (j-↑m) m) :
    ∀i,i<j → run x m i=y i := by
  let z := fun r : Nat => y (j-↑r-1)
  have trace (r w : Nat) (e : r+w=m) :
      ∀ i : Nat, frame x r (j-↑m-↑i-1)=Restart.rewind u r w z i := by
    induction r generalizing w with
    | zero =>
      intro i
      rw [Ruler.origin,a _ (by omega),under,
        show (j-↑m-(j-↑m-↑i-1)-1).toNat=i by omega,show w=m by omega]
    | succ r ih =>
      obtain ⟨q,b,v⟩ := (g r (by omega)).small
      apply Restart.recover b (y:=Restart.rewind u (r+1) w z)
      intro i
      rw [equivalent,v,ih (w+1) (by omega)]
      rfl
  intro i hi
  have b := trace m 0 rfl (j-i-1).toNat
  rw [frame,show j-↑m-↑(j-i-1).toNat-1+↑m=i by omega,Restart.rewind] at b
  dsimp only [z] at b
  rwa [show j-↑(j-i-1).toNat-1=i by omega] at b

theorem prepared (h : Fetch.Signal x j p (t+34*(8*k)) c) :
    ∀i,i< -4 → run (mount x j p t d y) (mark t) i=initial d y i :=
  restore west (fun i l=>idle h i (by unfold date;omega))

theorem enter (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (y : Row) :
    Fits (run (mount x j p t d y) (mark t+17)) (face (pulse true (decide (0<k) ^^ d) 1) y) := by
  rw [run_add]
  exact switch (prepared h) (pressure h)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Switch
