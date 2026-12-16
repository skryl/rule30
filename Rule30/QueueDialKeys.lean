import Rule30.QueueDialFoldResult

/-! Single-cell diagnostics anywhere in the physical XOR cascade.
At stage entry either the incoming accumulator or the fresh operand
can be changed. The same operand is visible in the answer cell seven
ticks before the computed result replaces it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
open Compass.Pulse (Word)
open QueueVeto
open CyclicScan
open Ruler (frame)

def stage (u : Word) := 9*u.length
def place (w u : Word) := Frontier.edge w.length-7*↑u.length
def copy (w : Word) (b : Bool) (s : Nat) (i : Int) :=
  Copper.flip (run (Frontier.train w b) s) i
def fired (w : Word) (b : Bool) (s : Nat) (i : Int) :=
  run (copy w b s i) (Frontier.ready w.length-s)
def effective (w : Word) (b : Bool) (s : Nat) (i : Int) :=
  s≤Frontier.ready w.length ∧ 0≤i ∧
  (∀j<↑(Frontier.ready w.length),fired w b s i j=false) ∧
  fired w b s i (Frontier.ready w.length)= !Parity.bit w b

theorem inverse (w : Word) (b : Bool) : Duet.fold w (!b)= !Duet.fold w b := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rw [Duet.fold,Duet.fold,
      show (!b ^^ a)= !(b ^^ a) by cases a <;> cases b <;> rfl,ih]

private theorem signal {z : Row} {n : Nat} {e : Bool}
    (h : Duet.Entry z (Frontier.last n) (Frontier.gate (Frontier.last n)) e) :
    (∀i<↑(Frontier.ready n),run z 10 i=false) ∧ run z 10 (Frontier.ready n)= !e := by
  have g := Frontier.drop h
  have u : Frontier.last n-16+↑(10:Nat)=↑(Frontier.ready n) := by
    unfold Frontier.last Frontier.edge Frontier.ready;omega
  refine ⟨?_,?_⟩
  · intro i l
    have t := g.1 (i-↑(10:Nat)) (by omega)
    rwa [frame,Int.sub_add_cancel] at t
  rw [←u]
  exact g.2.1

variable (w : Word) (b : Bool)

theorem send {s : Nat} {i : Int} (l : s≤9*w.length) (z : 0≤i)
    (h : Duet.Entry (run (copy w b s i) (9*w.length-s)) (Frontier.last w.length)
      (Frontier.gate (Frontier.last w.length)) (Parity.bit w b)) :
    effective w b s i := by
  have e := signal h
  rw [←run_add,show 9*w.length-s+10=Frontier.ready w.length-s by unfold Frontier.ready;omega] at e
  exact ⟨by unfold Frontier.ready;omega,z,e⟩

variable (u v : Word)

theorem accumulator (a : w=u++v) : effective w b (stage u) (place w u) := by
  have h := Frontier.input w b
  rw [Frontier.layout] at h
  have l : w.length=u.length+v.length := by rw [a,List.length_append]
  have r : Frontier.gate (Frontier.last w.length) (Frontier.edge w.length-7*↑w.length-1)=false :=
    Duet.low _ _ _
  have g := Duet.Entry.prefix (u:=u) (v:=v) (by rw [←a];exact h) (by rw [←a];exact r)
  have p := (Duet.change.apply g true).through
    (show Frontier.gate (Frontier.last w.length) (place w u-7*↑v.length-1)=false by
      rw [show place w u-7*↑v.length-1=Frontier.edge w.length-7*↑w.length-1 by unfold place;omega]
      exact r)
  apply send _ _ (by unfold stage;omega) (by unfold place Frontier.edge;omega)
  rw [show 9*w.length-stage u=9*v.length by unfold stage;omega,
    ←Frontier.folded,a,Duet.fold.append]
  rw [Bool.xor_true,inverse u,Bool.not_not] at p
  have y : Frontier.edge w.length-7*↑u.length-7*↑v.length=Frontier.last w.length := by
    unfold Frontier.last;omega
  rw [y] at p
  rw [a] at p
  exact p

variable (p : Bool)

private theorem incoming (a : w=u++p::v) :
    Duet.Entry (run (Frontier.train w b) (stage u)) (place w u)
      (Duet.lay (place w u) p
        (Duet.prepare (place w u-7) v (Frontier.gate (Frontier.last w.length))))
      (Duet.fold u (!b)) := by
  have h := Frontier.input w b
  rw [Frontier.layout] at h
  have r : Frontier.gate (Frontier.last w.length) (Frontier.edge w.length-7*↑w.length-1)=false :=
    Duet.low _ _ _
  exact Duet.Entry.prefix (u:=u) (v:=p::v) (by rw [←a];exact h) (by rw [←a];exact r)

theorem operand (a : w=u++p::v) : effective w b (stage u) (place w u-9) := by
  have l : w.length=u.length+(v.length+1) := by rw [a,List.length_append,List.length_cons]
  have r : Frontier.gate (Frontier.last w.length) (place w u-7-7*↑v.length-1)=false := by
    rw [show place w u-7-7*↑v.length-1=Frontier.last w.length-1 by unfold place Frontier.last;omega]
    exact Duet.low _ _ _
  have h := (((incoming w b u v p a).switch true).next
    (Duet.prepare.reserve _ _ _ r)).through r
  apply send _ _ (by unfold stage;omega) (by unfold place Frontier.edge;omega)
  have z : (Duet.fold u (!b) ^^ (p ^^ true))=(Duet.fold u b ^^ p) := by
    rw [inverse];cases Duet.fold u b <;> cases p <;> decide
  rw [←run_add,z,show place w u-7-7*↑v.length=Frontier.last w.length by
    unfold Frontier.last place;omega] at h
  rw [show 9*w.length-stage u=9+9*v.length by unfold stage;omega,
    ←Frontier.folded,a,Duet.fold.append,Duet.fold]
  rw [a] at h
  exact h

theorem twin (a : w=u++p::v) :
    fired w b (stage u+2) (place w u-7)=fired w b (stage u) (place w u-9) := by
  have l : w.length=u.length+(v.length+1) := by rw [a,List.length_append,List.length_cons]
  have h := (incoming w b u v p a).transfer true
  rw [fired,fired,copy,copy,run_add]
  change run (Duet.change (run (run (Frontier.train w b) (stage u)) 2) _ true) _=_
  rw [h,←run_add,show 2+(Frontier.ready w.length-(stage u+2))=Frontier.ready w.length-stage u by
    unfold Frontier.ready stage;omega]
  rfl

theorem stored (a : w=u++p::v) : effective w b (stage u+2) (place w u-7) := by
  have l : w.length=u.length+(v.length+1) := by rw [a,List.length_append,List.length_cons]
  rw [effective,twin w b u v p a]
  exact ⟨by unfold stage Frontier.ready;omega,by unfold place Frontier.edge;omega,
    (operand w b u v p a).2.2⟩

theorem answer (a : w=u++p::v) : effective w b (stage u+9) (place w u-7) := by
  have g := accumulator w b (u++[p]) v (by simpa [List.append_assoc] using a)
  rw [show stage (u++[p])=stage u+9 by simp [stage];omega,
    show place w (u++[p])=place w u-7 by simp [place];omega] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
