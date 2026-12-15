import Rule30.CompassBellApertureSevenTorchCount

namespace Rule30.Watched.Control.Seven.Edge.Torch
open Rotor (cost length site Veto)

def size (m k : Nat) := 6*(startTime m k+42)
def install (m k : Nat) (p q : Bool) :=
  shell (blocks m) (size m k) (fun cs => initial cs k p q)
def source (cs : List Bool) (k : Nat) (p q : Bool) :=
  Anchor.begin (initial cs k p q) (size cs.length k) (blocks cs.length+3)

theorem split (cs : List Bool) (k : Nat) (p q : Bool) :
    (∀ i : Int,i≤0 → initial cs k p q i=controller cs.length k p q (-i).toNat) ∧
    (∀ i : Int,0<i → initial cs k p q i=stream cs i) :=
  ⟨fun _ h => if_pos h,fun _ h => if_neg (by omega)⟩

theorem leftEnd (cs : List Bool) (k : Nat) (p q : Bool) (j : Nat) :
    initial cs k p q (-↑(j+size cs.length k:Nat))=alternating j := by
  rw [(split cs k p q).1 _ (by omega),show (- -↑(j+size cs.length k:Nat):Int).toNat=
    j+size cs.length k by omega]
  exact Rotor.tail (startTime cs.length k) 0 (Rotor.gate false p q) j

theorem exterior (cs : List Bool) (k : Nat) (p q : Bool)
    (i : Int) (u : 15*blocks cs.length+38<i) : initial cs k p q i=wall 0 i := by
  have v := (finite (rest cs.length) (false::cs)).upper i
  rw [←(geometry cs).1] at v
  rw [(split cs k p q).2 _ (by omega),stream,combined,base (v (by unfold upper;omega)),
    front,FeedRail.shift,head,if_neg (by omega),wall,wall,
    show (i-↑(15*blocks cs.length:Nat))%15=i%15 by omega]

theorem supported (cs : List Bool) (k : Nat) (p q : Bool) :
    Anchor.Support (initial cs k p q) (size cs.length k) (blocks cs.length+3) := by
  constructor
  · unfold size;omega
  · intro i
    rw [FeedRail.shift,show (-↑i-↑(size cs.length k):Int)= -↑(i+size cs.length k:Nat) by omega]
    exact leftEnd cs k p q i
  intro i l;exact exterior cs k p q i (by omega)

theorem wired (cs : List Bool) (k : Nat) (p q : Bool) :
    (install cs.length k p q).row cs=initial cs k p q := by
  apply shell_eq
  · exact leftEnd cs k p q
  intro i u
  exact exterior cs k p q i (by unfold literalB at u;omega)

theorem copyRecords {r : Nat} {cs : List Bool} {x y : Row} (a : Records r cs x)
    (h : ∀ d≤cost cs,∀ i : Int,0<i → run y d i=run x d i) : Records r cs y := by
  induction cs generalizing x y with
  | nil => trivial
  | cons b cs ih =>
    obtain ⟨w,v,t⟩ := a
    have l := positive b
    change y (site (remaining r cs))=(!b) ∧ Veto (remaining r cs) b y ∧ _
    refine ⟨?_,?_,ih t ?_⟩
    · exact (h 0 (Nat.zero_le _) _ (by unfold site;omega)).trans w
    · rw [Veto,h 55 (by rw [cost];omega) _ (by unfold Rotor.contact;omega),
        h 55 (by rw [cost];omega) _ (by unfold Rotor.contact;omega)]
      exact v
    intro d u i p
    rw [←run_add,←run_add]
    exact h _ (by rw [cost];omega) _ p

theorem installed (cs : List Bool) (k : Nat) (p q : Bool) (u : k≤cs.length+1) :
    Records (rest cs.length) (false::cs) (initial cs k p q) := by
  apply copyRecords (signal cs).1
  intro d w i l
  let y := delayRail (reader p q) (0+d) (startTime cs.length k-d)
  have h := prelude y (d:=0) (n:=d) (stable (ready cs) (geometry cs).2)
    (fun j a => (signal cs).2.1 j (by omega))
  have z : initial cs k p q=paste (delayRail y 0 d) (stream cs) := by
    unfold initial controller y
    rw [←Duet.Loop.delay_add,Nat.add_sub_of_le (Nat.le_trans w (space cs u).1)]
  rw [z,stream,h.eq,paste,if_neg (by omega)]

theorem quiet (cs : List Bool) (k : Nat) (p q : Bool) (u : k≤cs.length+1) :
    ∀ i<cost (false::cs),¬alarm.fires (run (initial cs k p q) i) := by
  let d := cost (false::cs)
  let y := delayRail (reader p q) (0+d) (startTime cs.length k-d)
  have h := prelude y (d:=0) (n:=d) (stable (ready cs) (geometry cs).2) (signal cs).2.1
  unfold y at h
  rw [←Duet.Loop.delay_add,Nat.add_sub_of_le (space cs u).1] at h
  exact h.silent

end Rule30.Watched.Control.Seven.Edge.Torch
