import Rule30.ForwardLoomToggleGate

/-! The eastern source is the original Relay row translated by
whole periods. Each extra period adds eleven changes of mode.
The western command is translated in time independently. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth)
open Memory (raw)
open Center.Reverse (word)

def east (x : Row) (j : Nat) : Row := fun i => x (i-143*↑j)
def due (t k : Nat) := 189+209*t+286*k
def line (m : Nat) (b : Bool) (j k : Nat) :=
  join (east (raw m b) j) (due (depth m) k)

variable {x : Row} {n j k m : Nat} {b : Bool}

theorem moving (x : Row) (j t : Nat) : run (east x j) t=east (run x t) j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    simp only [east,step]
    rw [show i-1-143*↑j=i-143*↑j-1 by omega,show i+1-143*↑j=i-143*↑j+1 by omega]

theorem movingWord (x : Row) (j : Nat) (a : Int) (l : Nat) :
    word (east x j) a l=word x (a-143*↑j) l := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    rw [word,word,ih,show a+1-143*↑j=a-143*↑j+1 by omega]
    rfl

theorem movingArmed (h : Armed x (site n)) (j : Nat) :
    Armed (east x j) (site (n+11*j)) := by
  have a : site (n+11*j)-143*↑j=site n := by dsimp [site];omega
  constructor
  · intro i hi
    rw [east,h.1 _ (by omega)]
    apply same
    omega
  rw [movingWord,a,h.2]

theorem Packet.moving (h : Packet x n b) (j : Nat) :
    Packet (east x j) (n+11*j) b := by
  have a : atSite (n+11*j)-143*↑j=atSite n := by dsimp [atSite,site];omega
  constructor
  · intro i hi
    rw [east,h.1 _ (by omega)]
    apply same
    omega
  rw [movingWord,a,h.2]

theorem synchronized (m j k : Nat) : aligned (22+11*j) (due (depth m) k) := by
  dsimp [aligned,due]
  omega

theorem dispatch (m j : Nat) :
    Packet (run (east (raw m true) j) (depth m+189)) (8*depth m+11*j) false := by
  rw [moving,run_add,raw,Relay.arrivalRow]
  exact (launch _ _).moving j

theorem quietSource (m j t : Nat) (e : b=false ∨ t<depth m+189) :
    ¬lit (run (east (raw m b) j) t) := by
  rw [moving]
  have p : Base (east (run (raw m b) t) j) 2 (40+39*↑t) := by
    intro i hi
    rw [east,track (Memory.top m b) _ _ (by dsimp [site];omega)]
    · apply same
      omega
    intro u hu
    exact Memory.noReport _ _ _ (e.imp_right (fun _ => by have := Memory.total m;omega))
  exact p.quiet (by decide) (by omega)

theorem transitTime (m j : Nat) :
    first (east (raw m true) j) (due (depth m) j+16) := by
  rw [show due (depth m) j+16=depth m+189+(16+26*(8*depth m+11*j)) by dsimp [due];omega]
  exact first.shift (dispatch m j).report (fun t ht => quietSource m j t (.inr ht))

theorem arrival (m j : Nat) :
    Packet (run (east (raw m true) j) (due (depth m) j)) 0 (mark j) := by
  have p : Packet (run (east (raw m true) j) (depth m+189)) (0+(8*depth m+11*j)) false := by
    rw [Nat.zero_add]
    exact dispatch m j
  rw [show due (depth m) j=depth m+189+26*(8*depth m+11*j) by dsimp [due];omega,run_add]
  have q := p.travel
  rw [Bool.false_xor,show mark (8*depth m+11*j)=mark j by
    unfold mark;apply Bool.eq_iff_iff.mpr;simp;omega] at q
  exact q

theorem earlier (m : Nat) (a : j<k) :
    first (line m true j k) (due (depth m) j+16) :=
  early (transitTime m j) (by dsimp [due];omega)

theorem matched (m j : Nat) :
    (j%2=0 → first (line m true j j) (due (depth m) j+16)) ∧
    (j%2=1 → ¬rings (line m true j j)) := by
  have p := field (movingArmed (Memory.top m true) j) (synchronized m j j) (transitTime m j).2
  have a := timely p (arrival m j)
  exact ⟨fun _ => a.1 (by unfold mark;exact decide_eq_false (by omega)),
    fun h => a.2 (by unfold mark;exact decide_eq_true h)⟩

theorem later (m : Nat) (a : k<j) : ¬rings (line m true j k) :=
  late (movingArmed (Memory.top m true) j) (by omega) 0
    (by rw [Nat.zero_add];exact synchronized m j k)
    (fun t ht => (transitTime m j).2 _ (by dsimp [due] at *;omega))

theorem live (m j k : Nat) : ¬rings (line m false j k) :=
  late (movingArmed (Memory.top m false) j) (by omega) 0
    (by rw [Nat.zero_add];exact synchronized m j k)
    (fun t _ => quietSource m j t (.inl rfl))

end Rule30.ForwardLoom.Toggle
