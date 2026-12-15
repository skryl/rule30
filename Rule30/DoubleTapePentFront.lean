import Rule30.DoubleTapePentRewriteGap

/-!
Five distinct packet states survive an arbitrarily wide blank strip.
A recoding turn produces five leading words. After four to six westward ticks
each of these is periodic with period dividing four, independent of all
sites above its certified width.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
open Two.Feedback Control Routing.Op Rule30.Packet Rule30.Plan.Packed
open Rewrite (spacer safe_gap)
set_option Elab.async false

abbrev Offset := Fin 3

def width (s : State) := [10,9,10,8,11][s.val]!
def sent (s : State) := [19,59,275,96,1408][s.val]!
def phase (r : Offset) (s : State) :=
  [[531,123,787,96,1408],[635,275,891,96,384],[787,379,531,96,1408]][r.val]![s.val]!
def active (s : State) := decide (s.val<3)
def source (y : Row) := Dense.load [441872] y
def initial (r : Offset) := 4+r.val
def distance (n : Nat) (r : Offset) := initial r+4*n

theorem source_safe : Dense.safe 441872=true := by decide +kernel

private def plan (s : State) :=
  Stride.parse (["33313","13333","13333","13333","31333"][s.val]!)

private theorem checked (s : State) :
    Stride.elapsed (plan s)=13 ∧
    Stride.checkSteps (sent s) (width s) 27 (join 1 19 441872 (Five.packet s)) (plan s)=true :=
  by decide +revert +kernel

variable {r : Offset} {x y : Row} {s : State} {n k : Nat}

theorem source.pins (e : Pins x n y) : Pins (source x) (19+n) (source y) :=
  Dense.pins (qs:=[441872]) (by rw [List.all_cons];simp [source_safe]) e

theorem launch (h : Five.Held x (source y) s) :
    LeftEq (Recurrent.frame x 1) y ∧ Has (Recurrent.frame x 1) 0 (width s) (sent s) := by
  obtain ⟨a,b⟩ := readied (Dense.shielded source_safe) h.base
  have e : Has x (-19) 19 441872 := a
  obtain ⟨t,u⟩ := checked s
  have c := Stride.sound (e.append h.data) u
  rw [t] at c
  constructor
  · intro j hi
    have z := b j hi
    change run x 13 (j+13-19)=y j at z
    rw [show j+13-19=j-6 by omega] at z
    exact z
  intro i hi
  rw [c i hi,Recurrent.frame]
  congr 1
  omega

theorem clear (h : LeftEq x ((spacer k).load y)) (j : Int)
    (lo : -2*(k:Int)≤j) (hi : j<0) : x j=false := by
  have a := (readied (safe_gap k) h).1 (j+2*k).toNat (by change _<2*k;omega)
  change (0:Nat).testBit _=x (-↑(2*k:Nat)+↑(j+2*k).toNat) at a
  rw [Nat.zero_testBit,show -↑(2*k:Nat)+↑(j+2*k).toNat=j by omega] at a
  exact a.symm

theorem far (h : LeftEq x ((spacer k).load y)) : LeftEq (Rewrite.wait x k) y := by
  intro j hi
  have a := (readied (safe_gap k) h).2 j hi
  change run x k (j+↑k-↑(2*k:Nat))=y j at a
  rw [show j+↑k-↑(2*k:Nat)=j-↑k by omega] at a
  exact a

theorem wait_eq (x : Row) (k : Nat) : Rewrite.wait x k=Five.Guarded.after x k (2*k) := by
  funext j
  rw [Rewrite.wait,Rewrite.offset,Five.Guarded.after,shift,Ruler.frame]
  congr 1
  omega

theorem wait_add (x : Row) (a b : Nat) : Rewrite.wait x (a+b)=Rewrite.wait (Rewrite.wait x a) b := by
  rw [wait_eq,wait_eq,wait_eq,Five.Guarded.after_after,Nat.mul_add]

private theorem still (x : Row) (i : Int) (k : Nat)
    (e : ∀ j : Int, i-↑k≤j → j≤i+↑k → x j=false) : run x k i=false := by
  induction k generalizing i with
  | zero => exact e i (by omega) (by omega)
  | succ k ih =>
    rw [run,Rule30.step,ih _ (fun j lo hi => e j (by omega) (by omega)),
      ih _ (fun j lo hi => e j (by omega) (by omega)),
      ih _ (fun j lo hi => e j (by omega) (by omega))]
    rfl

private theorem step {a b : Nat} (lo : ∀ j : Int, -2*(k:Int)≤j → j<0 → x j=false)
    (h : Has x 0 (width s) a)
    (u : agree (width s) (Rule30.Packet.evolve (join 1 (2*k) 0 a) k) b=true) :
    Has (Rewrite.wait x k) 0 (width s) b := by
  have l : Has x (-↑(2*k:Nat)) (2*k) 0 := fun i hi => (Nat.zero_testBit _).trans
    (lo _ (by omega) (by omega)).symm
  have g : Has x (-↑(2*k:Nat)+↑(2*k:Nat)) (width s) a := by rwa [show (-↑(2*k:Nat)+↑(2*k:Nat):Int)=0 by omega]
  have d := ((l.append g).after (m:=width s) k (by omega)).replace (Nat.le_refl _) u
  intro i hi
  rw [d i hi,Rewrite.wait,Rewrite.offset]
  congr 1
  omega

private theorem cycle (r : Offset) (s : State) :
    agree (width s) (Rule30.Packet.evolve (join 1 (2*initial r) 0 (sent s)) (initial r)) (phase r s)=true ∧
    agree (width s) (Rule30.Packet.evolve (join 1 8 0 (phase r s)) 4) (phase r s)=true :=
  by decide +revert +kernel

theorem travel (l : ∀ j : Int, -2*(distance n r:Int)≤j → j<0 → x j=false)
    (h : Has x 0 (width s) (sent s)) :
    Has (Rewrite.wait x (distance n r)) 0 (width s) (phase r s) := by
  induction n with
  | zero => exact step (k:=initial r) l h (cycle r s).1
  | succ n ih =>
    have d : distance (n+1) r=distance n r+4 := by unfold distance;omega
    rw [d] at l ⊢
    rw [wait_add]
    apply step (k:=4) (s:=s) (a:=phase r s) (b:=phase r s) _ (ih (fun _ lo hi => l _ (by omega) hi)) (cycle r s).2
    intro j lo hi
    exact still x (j-↑(distance n r)) (distance n r) (fun _ a b => l _ (by omega) (by omega))

theorem across (h : Five.Held x (source ((spacer (distance n r)).load y)) s) :
    let z := Rewrite.wait (Recurrent.frame x 1) (distance n r)
    LeftEq z y ∧ Has z 0 (width s) (phase r s) := by
  obtain ⟨a,b⟩ := launch h
  exact ⟨far a,travel (clear a) b⟩

theorem low (r : Offset) (s : State) : (phase r s).testBit 0=active s := by decide +revert +kernel

theorem distinct (s v : State) (a : Has x 0 (width s) (phase r s))
    (b : Has x 0 (width v) (phase r v)) : s=v := by
  have c : ∀ o : Offset, ∀ j l : State,
      (∀ i : Fin 11, i.val<width j → i.val<width l →
        (phase o j).testBit i.val=(phase o l).testBit i.val) → j=l := by decide +kernel
  exact c r s v (fun i h k => (a i.val h).trans (b i.val k).symm)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
