import Rule30.DoubleRelayReelSweep

/-!
An actual first store on three independent inputs feeds both adjacent
results into the recurrent two-cell strip. Each later visit can be tested
at either complemented contact before the strip is regenerated.
-/
namespace Rule30.DoubleRelay.Reel.Sweep
open Packet Routing Routing.Op Diagonal.Packets.Spatial
set_option Elab.async false

def states (p : Pair) : Nat → Pair
  | 0 => p
  | k+1 => update true (states p k)

def seed (p : Pair) : Row := fun i =>
  if i<0 then stock.tape i else (row p).testBit i.toNat

structure Live (x : Row) (p : Pair) : Prop where
  west : LeftEq x stock.tape
  field : pair x p

variable {x : Row} {l a b : Bool} {p m : Pair}

theorem start (p : Pair) : Live (seed p) p := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i hi
  simp [seed]
  rw [if_neg (by omega)]

theorem Live.prepared (h : Live x p) : LeftEq x (command.load stock.tape) :=
  h.west.trans stock.fixed

theorem Live.instruction (h : Live x p) : command.Present x :=
  (readied safe h.prepared).1

theorem Live.change (h : Live x p) (m : Pair) :
    Live (advance x m) (xor (update true p) m) :=
  ⟨(send h.prepared h.field m).1,(send h.prepared h.field m).2⟩

theorem unit (x : Row) : visit 10 6 x 1=advance x blank := by
  rw [plain]
  funext j
  change run x 10 (j-6*(1:Int))=run x 10 (j+(10:Int)-16)
  congr 1
  omega

theorem Live.again (h : Live x p) (k : Nat) :
    Live (visit 10 6 x k) (states p k) := by
  induction k with
  | zero => rwa [visit_zero,states]
  | succ k ih =>
    rw [visit_add,unit,states]
    simpa [blank,xor] using ih.change blank

theorem Live.report (h : Live x p) (k : Nat) :
    decode (visit 10 6 x k)=states p k ∧
    run x (10*k+5) (3-6*(k:Int))=(!(states p (k+1)).1) ∧
    run x (10*k+9) (-4-6*(k:Int))=(!(states p (k+1)).2) := by
  have e := h.again k
  have z := contacts e.instruction e.field blank
  have u : run (visit 10 6 x k) 5 3=(!(states p (k+1)).1) := by
    simpa [blank,high,xor,states] using z.1
  have w : run (visit 10 6 x k) 9 (-4)=(!(states p (k+1)).2) := by
    rw [show 9=5+4 from rfl,run_add]
    simpa [blank,low,high,xor,states] using z.2.1
  rw [view] at u w
  exact ⟨e.field.read,u,w⟩

/-- Both contacts affect the next actual raw high output. The low
contact affects the next actual low output too. The complete pair is
retained since this two-cell rule is invertible. -/
theorem Live.edit (h : Live x p) (k : Nat) (m : Pair) (j : Nat) :
    let y := advance (visit 10 6 x k) m
    decode (visit 10 6 y j)=states (xor (states p (k+1)) m) j :=
  ((((h.again k).change m).again j).field.read)

theorem two (p : Pair) : update true (update true p)=p := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem injective {p q : Pair} (k : Nat) (e : states p k=states q k) : p=q := by
  induction k with
  | zero => exact e
  | succ k ih =>
    apply ih
    rw [states,states] at e
    exact (two _).symm.trans ((congrArg (update true) e).trans (two _))

theorem Live.independent (h : Live x p) (k j : Nat) (m n : Pair) :
    decode (visit 10 6 (advance (visit 10 6 x k) m) j)=
    decode (visit 10 6 (advance (visit 10 6 x k) n) j) ↔ m=n := by
  rw [h.edit k m j,h.edit k n j]
  constructor
  · intro e
    have z := injective j e
    have cancel (u m n : Pair) : xor u m=xor u n → m=n := by
      obtain ⟨a,b⟩ := u
      obtain ⟨c,d⟩ := m
      obtain ⟨f,g⟩ := n
      decide +revert +kernel
    exact cancel _ _ _ z
  · rintro rfl
    rfl

theorem periodic (p : Pair) : Repeats (seed p) (-17) (2^20) := by
  have e := start p
  apply Stock.period stock (t:=10) (by decide) e.west
  have h := (e.again 1).west
  rwa [unit,plain] at h

def opening (l : Bool) (p : Pair) : Row := fun i =>
  if i<0 then (store false).load stock.tape i else (Reel.field l p.1 p.2).testBit i.toNat
def land (x : Row) : Row := (store false).turn x

/-- The initial left boundary can vary freely. All three cells participate
in the physical first update. Later sweeps use left 1 and right 0. -/
theorem launch (e : LeftEq x ((store false).load stock.tape))
    (d : cell x l p.1 p.2) : Live (land x) (update l p) := by
  obtain ⟨u,v⟩ := readied (storeSafe false) e
  have h := (ready u d).1
  refine ⟨v,?_⟩
  have r (a b : Bool) : rule a b false=b := by decide +revert +kernel
  unfold update
  rw [r]
  exact h

theorem opened (l : Bool) (p : Pair) : Live (land (opening l p)) (update l p) := by
  apply launch (fun _ h => if_pos h)
  intro i hi
  simp [opening]
  rw [if_neg (by omega)]

theorem sweep (l : Bool) (p : Pair) (k : Nat) :
    let x := opening l p
    let j := -9-6*(k:Int)
    let t := 15+10*k
    let q := states (update l p) k
    (run x t (j+6),run x t (j+3))=q ∧
    (!run x (t+5) (j+3),!run x (t+9) (j-4))=update true q := by
  have z := (opened l p).report k
  have r (x : Row) (t : Nat) (j : Int) : run (land x) t j=run x (15+t) (j-9) := by
    have e : land x=fun i => run x 15 (i-9) := by
      funext i
      change run x 15 (i+(15:Int)-24)=run x 15 (i-9)
      congr 1
      omega
    rw [e,Recurrent.translate,run_add]
  simp only [decode,visit,r,states] at z
  dsimp only
  rw [show -9-6*(k:Int)+6=6-6*k-9 by omega,
    show -9-6*(k:Int)+3=3-6*k-9 by omega,
    show -9-6*(k:Int)-4= -4-6*k-9 by omega,Nat.add_assoc,Nat.add_assoc,z.2.1,z.2.2]
  exact ⟨z.1,by simp⟩

end Rule30.DoubleRelay.Reel.Sweep
