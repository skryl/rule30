import Rule30.GridRevisitOdometerRetention

/-!
Post-contact operation. A permanent bit difference becomes an opposite
write/hold command on the adjacent ray whenever its other input is zero.
A single eastern high forces such opportunities in every sufficiently
long interval. This concerns raw updates on the running rows.
-/
namespace Rule30.Grid.Revisit.Meter
open HiddenTile
open Ruler (frame)

def writes (x : Row) (t : Nat) (j : Int) := frame x t j ^^ frame x (t+1) j
def held (x : Row) (r : Int) := ∀t, frame x t r=true

theorem rule (x : Row) (t : Nat) (j : Int) :
    writes x t j=(frame x t (j+1) || frame x t (j+2)) := by
  rw [writes,HiddenTile.advance]
  simp [localRule]

variable {x y : Row} {j r : Int}

theorem switches (t : Nat) (p : frame x t (j+1)=true) :
    frame x (t+1) j=(!frame x t j) := by
  rw [HiddenTile.advance,p]
  simp [localRule]

theorem opportunities (h : held x r) (l : j<r) (t : Nat) :
    ∃u, t≤u ∧ u<t+(r-j).toNat ∧ frame x u (j+1)=true := by
  suffices ∀d, (r-j).toNat=d →
      ∃u, t≤u ∧ u<t+d ∧ frame x u (j+1)=true from this _ rfl
  intro d
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    intro e
    by_cases q : j+1=r
    · exact ⟨t,by omega,by omega,by rw [q];exact h t⟩
    obtain ⟨u,g,k,c⟩ := ih (j:=j+1) (by omega) (by omega)
    cases v : frame x u (j+1) with
    | true => exact ⟨u,g,by omega,v⟩
    | false => exact ⟨u+1,by omega,by omega,by rw [switches u c,v];rfl⟩

theorem zero (h : held x r) (l : j<r) (t : Nat) :
    ∃u, t≤u ∧ u≤t+(r-j).toNat ∧ frame x u j=false := by
  obtain ⟨u,g,k,c⟩ := opportunities h l t
  cases v : frame x u j with
  | true => exact ⟨u+1,by omega,by omega,by rw [switches u c,v];rfl⟩
  | false => exact ⟨u,g,by omega,v⟩

theorem dispatch (q : Rightmost x y j) (t : Nat) :
    writes x t (j-1)≠writes y t (j-1) ↔ frame x t (j+1)=false := by
  have b := Ruler.front q t
  rw [rule,rule,show j-1+1=j by omega,show j-1+2=j+1 by omega,←b.2 (j+1) (by omega)]
  exact (by decide : ∀a b c : Bool,a≠b → ((a || c)≠(b || c) ↔ c=false)) _ _ _ b.1

theorem usage (q : Rightmost x y j) (h : held x r) (l : j+1<r) (t : Nat) :
    ∃u, t≤u ∧ u≤t+(r-(j+1)).toNat ∧ writes x u (j-1)≠writes y u (j-1) := by
  obtain ⟨u,g,k,c⟩ := zero h l t
  exact ⟨u,g,k,(dispatch q u).mpr c⟩

namespace Board
open Fir (view)
open Quart (Job State)
open Quart.Finite (legal)

def marker (qs : List Job) (w : Bits) : Int := 8+↑(start qs w)-place w

variable {qs : List Job} {w : Bits} {s : State}

theorem eastHigh (a : Nat) (qs : List Job) (w : Bits) (s : State) :
    held (reading a qs w s) (marker qs w) := by
  have p : Rightmost (row a qs w s) (fun _ => false) 8 := by
    constructor
    · rw [row,if_neg (by unfold left place floor;omega),ideal,Quart.Raw.seed,if_neg (by decide),
        if_pos (by decide)]
      exact (by decide : ∀s : State,(Quart.Raw.bits s).testBit 8≠false) s
    exact fun i hi => exterior a qs w s i (by omega)
  have b (n : Nat) : run (fun _ => false) n=(fun _ => false) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run,ih];rfl
  intro t
  have g := (p.after (start qs w+t)).1
  rw [b] at g
  rw [reading,meter,frame,Fir.view_run,←run_add,view,
    show place w+(marker qs w+↑t)=8+↑(start qs w+t:Nat) by unfold marker;omega]
  exact (by decide : ∀a : Bool,a≠false → a=true) _ g

theorem retainedUse (h : legal s qs) (a : Nat) (w : Bits) (k t : Nat)
    (l : floor a w≤tap k) :
    ∃u, t≤u ∧ u≤t+(marker qs w-(tap k+1)).toNat ∧
      writes (reading a qs w s) u (tap k-1)≠
      writes (reading (a+2^k) qs w s) u (tap k-1) := by
  have p := retained h a w k 0 l
  rw [Ruler.origin,Ruler.origin] at p
  have q : Rightmost (reading a qs w s) (reading (a+2^k) qs w s) (tap k) :=
    ⟨Ne.symm p.1,fun j l => (p.2 j l).symm⟩
  exact usage q (eastHigh a qs w s) (by have := western k;unfold marker place;omega) t

def flip (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

theorem single (a : Nat) (qs : List Job) (w : Bits) (s : State) (j : Int)
    (l : j+1<marker qs w) (b t : Nat) :
    let z := frame (reading a qs w s) b
    ∃u, t≤u ∧ u≤t+(marker qs w-(j+1)).toNat ∧
      writes z u (j-1)≠writes (flip z j) u (j-1) := by
  let z := frame (reading a qs w s) b
  have q : Rightmost z (flip z j) j := by
    constructor
    · simp [flip]
    intro i hi
    simp [flip,show i≠j by omega]
  have g : held z (marker qs w) := by
    intro u
    rw [show z=frame (reading a qs w s) b by rfl,←Ruler.add]
    exact eastHigh _ _ _ _ _
  exact usage q g l t

theorem outputUsed (a : Nat) (qs : List Job) (w : Bits) (s : State) (t : Nat) :
    let z := frame (reading a qs w s) (17*delay qs w s+12)
    ∃u, t≤u ∧ u≤t+(marker qs w+4).toNat ∧
      writes z u (-6)≠writes (flip z (-5)) u (-6) := by
  rw [show marker qs w+4=marker qs w-(-5+1) by omega]
  exact single a qs w s (-5) (by unfold marker place;omega) _ t

end Board
end Rule30.Grid.Revisit.Meter
