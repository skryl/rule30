import Rule30.CompassBellApertureSevenRotorTranscript

namespace Rule30.Watched.Control.Seven.Edge.Anchor

def Transcript (c : Configuration) (cs : List Bool) (y : Bool) :=
  ∃ j a z, c.tape.length≤j ∧ table.Clear c j a ∧ Commands a cs z ∧
    (reports z ↔ y=true) ∧ (y=false → alive z)

theorem replay {s : Row} {L R d r due : Nat} {cs : List Bool} {y : Bool}
    (h : Support s L R) (u : 17≤d) (a : d%7=0) (l : r+2*cs.length≤R)
    (q : Rotor.Trial s d r cs y due) :
    Transcript (begin s L R) cs y := by
  obtain ⟨p,f,g⟩ := q
  obtain ⟨t,x,b,z,e⟩ := timeline h d p
  have m := b.read (d:=d-1) (by omega) (by omega) 1 (by decide) (by unfold width;omega)
  have v : (input s L R).length≤t d := by
    have c := Nat.le_trans m.2.2.1 (Nat.le_of_lt m.2.1)
    rwa [show d-1+1=d by omega] at c
  obtain ⟨w,o,k⟩ := Mirror.execute cs (z.current h) (by omega) a l f
  refine ⟨_,_,_,v,e,o,k.exact.symm.trans (answer g),?_⟩
  intro p
  rw [p] at g
  exact k.forever g

end Rule30.Watched.Control.Seven.Edge.Anchor

namespace Rule30.Watched.Control.Seven.Edge.Rotor
open FeedRail
open Octo (State)

def size (N k : Nat) := 6*(deadline N k+42)
def raw (N k : Nat) (g : Gate) (w : List Bool) :=
  initial N k g (Octo.index (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false))
def install (N k : Nat) (g : Gate) := shell N (size N k) (raw N k g)
def source (N k : Nat) (g : Gate) (i : State) :=
  Anchor.begin (initial N k g i) (size N k) (N+2)

theorem tail (n d : Nat) (g : Gate) : Tail (delayRail (reader g) d n) (n+42) := by
  induction n generalizing d with
  | zero =>
    have a (cs : List Bool) : Tail (FeedRail.rewind cs terminal) (1+cs.length) := by
      induction cs with
      | nil => exact Tail.grow (r:=alternating) (n:=0) (fun _ => rfl) false
      | cons b cs ih => exact ih.grow b
    have u := a (pulses g)
    rw [show (pulses g).length=41 by simp [pulses]] at u
    exact u
  | succ n ih =>
    rw [delayRail,show n+1+42=n+42+1 by omega]
    exact (ih _).grow _

theorem exterior (N k : Nat) (g : Gate) (i : State) (j : Int) (v : 15*N+23<j) :
    initial N k g i j=wall 0 j := by
  rw [initial,paste,if_neg (by omega),Octo.flight,shift,Octo.patch,if_neg (by omega),wall,wall,
    show (j-↑(15*N:Nat))%15=j%15 by omega]

theorem leftEnd (N k : Nat) (g : Gate) (i : State) (j : Nat) :
    initial N k g i (-↑(j+size N k:Nat))=alternating j := by
  rw [initial,paste,if_pos (by omega),show (- -↑(j+size N k:Nat):Int).toNat=j+size N k by omega]
  exact tail (deadline N k) 0 g j

theorem supported (N k : Nat) (g : Gate) (i : State) :
    Anchor.Support (initial N k g i) (size N k) (N+2) := by
  constructor
  · unfold size;omega
  · intro j
    rw [shift,show (-↑j-↑(size N k):Int)= -↑(j+size N k:Nat) by omega]
    exact leftEnd N k g i j
  intro j p;exact exterior N k g i j (by omega)

theorem wired (N k : Nat) (g : Gate) (w : List Bool) :
    (install N k g).row w=raw N k g w := by
  apply shell_eq
  · exact leftEnd N k g _
  intro i l
  exact exterior N k g _ i (by unfold literalB at l;omega)

theorem literal (N k : Nat) (g : Gate) (a b c : Bool) (j : Fin 23) :
    (install N k g).row [a,b,c] (15*N+1+j.val)=Octo.data a b c j.val := by
  have e := Octo.literal N 0 a b c j
  rw [wired]
  rw [Octo.wired] at e
  change initial N k g _ _=_
  change Octo.initial N _ _ _=_ at e
  rw [initial,paste,if_neg (by omega)]
  rw [Octo.initial,paste,if_neg (by omega)] at e
  exact e

end Rule30.Watched.Control.Seven.Edge.Rotor
