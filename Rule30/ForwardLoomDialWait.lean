import Rule30.ForwardLoomDialWindow

/-! On the compared segment the external raw reader sees the
same command lengths and the same positive waits, using one
reference for both trajectories. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue.Fast renaming raw → header, shape → lengths
open Rotor.Front.Pair.Compass.Queue (launch cost)
open Rotor.Front.Pair.Compass.Queue.Flare

variable (n : Nat) {m k : Nat}

def move (x : Row) (t : Nat) :=
  ∃a b v,precision a (b::v)≤address n+1 ∧ (ref n).parse x a (b::v)=true ∧
    t=(ref n).rawWait (lengths program) x a b v

private theorem loadedRate (p : CTS.Program) (c : Clock) (m : Nat) (h : c.Loaded p) :
    (ForwardLoom.Lens.stretch c m 0).Loaded p :=
  (ForwardLoom.Lens.table c m 0 _).trans h

private theorem fixedRead (c : Clock) (x : Row) (u j : Nat)
    (a : c.Loaded program) (g : ∀i≥c.tap j,x i=c.row u i) :
    c.table (lengths program).sum x=header program := by
  apply Eq.trans _ (c.rawRead a u)
  unfold Clock.table
  congr 1
  funext i
  exact Ruler.same g _ _ (by unfold Clock.tap;omega)

theorem stored (e u : Nat) :
    (ref n).table (lengths program).sum (sampleAt n (start n e) u)=header program := by
  exact fixedRead (ref n) _ _ _ (loadedRate program _ (selected n)
    (Glass.literal program Lens.phaseFlag (index n))) (seen n e u)

theorem next (l : m≤n) (a : k≤(waiting n m).length)
    (b : Bool) {s : Bool} {v : Bits} (g : tape n m k b=s::v) (t : Nat) :
    let i := begin m+k
    move n (sampleAt n (origin n m b) (ageAt n i)) t ↔ t=cost program (3*i) s v := by
  let i := begin m+k
  let x := sampleAt n (origin n m b) (ageAt n i)
  have h : (ref n).table (lengths program).sum x=header program := by
    unfold x origin
    split
    · exact stored n _ _
    exact stored n _ _
  have d : (ref n).rawWait (lengths program) x (3*i) s v=cost program (3*i) s v := by
    rw [Clock.rawWait,h,Rotor.Front.Pair.Compass.Queue.Fast.fetched]
    rfl
  constructor
  · rintro ⟨j,y,u,z,p,rfl⟩
    obtain ⟨rfl,e⟩ := (interval n l a b _ _ z).mp p
    obtain ⟨rfl,rfl⟩ := List.cons.inj (e.trans g)
    exact d
  rintro rfl
  have p := fits n l a b
  have r := complete n l a b
  rw [g] at p r
  exact ⟨_,_,_,by unfold precision address;omega,r,d.symm⟩

theorem simultaneous (l : m≤n) (a : k<(waiting n m).length) :
    let i := begin m+k
    ∃t,0<t ∧ ageAt n i+t=ageAt n (i+1) ∧
      ∀b y,move n (sampleAt n (origin n m b) (ageAt n i)) y ↔ y=t := by
  let i := begin m+k
  have q := Nat.le_of_lt a
  obtain ⟨s,v,g⟩ : ∃s v,prefixAt n m k=s::v := by
    cases d : prefixAt n m k with
    | nil =>
      have u := congrArg List.length d
      rw [prefixAt,List.length_drop,List.length_nil] at u
      omega
    | cons b v => exact ⟨b,v,rfl⟩
  let tail := fun b => v++b::after n m k
  have r (b : Bool) : tape n m k b=s::tail b := by rw [tape,g];rfl
  have z : i+1≤index n := by
    have := (width n l).1
    have := (inside n l).2
    unfold i;omega
  have e := date n (by omega : i≤index n)
  have f : (atStep n i).tape=s::tail true := by rw [current n l q];exact r _
  rw [f] at e
  have u : (clock n (entry n)).E=launch 0 (raw n true) := rfl
  obtain ⟨_,_,t,p,b,d,_⟩ := Focus.Path.move (loaded n (entry n)) u
    (Lens.existsAt n true z).1
  have y := ((clock n (entry n)).rawMove (loaded n _) e t).mp ((b t).mpr rfl)
  refine ⟨t,p,d,?_⟩
  intro bit w
  have fwd := next n l q bit (r bit) w
  dsimp only at fwd
  rw [fwd,y]
  simp [cost,Rotor.Front.Pair.Compass.Queue.limit,tail,i]

end Rule30.SparseTag.Ratio.Dial
