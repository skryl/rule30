import Rule30.CompassBellApertureSevenOctoChoice

/-!
The data patch and the stationary selector are independent. Each
input has its own sites, with fixed polarity. Choosing a program
never changes the data encoding.
-/
namespace Rule30.Watched.Control.Seven.Edge.Octo
open FeedRail

def size (N : Nat) := 6*(time N+41)
def raw (N : Nat) (g : Gate) (w : List Bool) :=
  initial N g (index (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false))
def install (N : Nat) (g : Gate) := shell N (size N) (raw N g)

theorem tail (n d : Nat) (g : Gate) : Tail (delayRail (reader g) d n) (n+41) := by
  induction n generalizing d with
  | zero =>
    have a (cs : List Bool) : Tail (FeedRail.rewind cs terminal) (1+cs.length) := by
      induction cs with
      | nil => exact Tail.grow (r:=alternating) (n:=0) (fun _ => rfl) false
      | cons b cs ih => exact ih.grow b
    have u := a (pulses g)
    rw [show (pulses g).length=40 by simp [pulses]] at u
    exact u
  | succ n ih =>
    rw [delayRail,show n+1+41=n+41+1 by omega]
    exact (ih _).grow _

theorem exterior (N : Nat) (g : Gate) (s : State) (i : Int) (v : 15*N+23<i) :
    initial N g s i=wall 0 i := by
  rw [initial,paste,if_neg (by omega),flight,shift,patch,if_neg (by omega),wall,wall,
    show (i-↑(15*N:Nat))%15=i%15 by omega]

theorem leftEnd (N : Nat) (g : Gate) (s : State) (j : Nat) :
    initial N g s (-↑(j+size N:Nat))=alternating j := by
  rw [initial,paste,if_pos (by omega),show (- -↑(j+size N:Nat):Int).toNat=j+size N by omega]
  exact tail (time N) 0 g j

theorem supported (N : Nat) (g : Gate) (s : State) :
    Anchor.Support (initial N g s) (size N) (N+2) := by
  constructor
  · unfold size;omega
  · intro i
    rw [shift,show (-↑i-↑(size N):Int)= -↑(i+size N:Nat) by omega]
    exact leftEnd N g s i
  intro i p;exact exterior N g s i (by omega)

theorem wired (N : Nat) (g : Gate) (w : List Bool) :
    (install N g).row w=raw N g w := by
  apply shell_eq
  · exact leftEnd N g _
  intro i l
  exact exterior N g _ i (by unfold literalB at l;omega)

def data (a b c : Bool) (j : Nat) :=
  (0x6596a4:Nat).testBit j ^^
    (if (0x100400:Nat).testBit j then a else if (0x0c0285:Nat).testBit j then b
     else if (0x42c10a:Nat).testBit j then c else false)

theorem disjoint : (0x100400:Nat) &&& 0x0c0285=0 ∧
    (0x0c0285:Nat) &&& 0x42c10a=0 ∧ (0x42c10a:Nat) &&& 0x100400=0 := by decide +kernel

theorem literal (N : Nat) (g : Gate) (a b c : Bool) (j : Fin 23) :
    (install N g).row [a,b,c] (15*N+1+j.val)=data a b c j.val := by
  have k : ∀ a b c : Bool,∀ i : Fin 23,
      (payload (index a b c)).testBit i.val=data a b c i.val := by decide +kernel
  rw [wired]
  change initial N g (index a b c) _=_
  have u := j.isLt
  rw [initial,paste,if_neg (by omega),flight,shift,patch,if_pos (by omega),
    show (15*(N:Int)+1+↑j.val-↑(15*N:Nat)-1).toNat=j.val by omega,k]

theorem fixed (N : Nat) (g : Gate) (a b c : Bool) (i : Int)
    (l : i≤15*N ∨ 15*N+23<i) :
    (install N g).row [a,b,c] i=(install N g).row [false,false,false] i := by
  rw [wired,wired]
  simp only [raw,initial,paste,flight,shift,patch,if_neg (show ¬(1≤i-↑(15*N:Nat) ∧
    i-↑(15*N:Nat)≤23) by omega)]

end Rule30.Watched.Control.Seven.Edge.Octo
