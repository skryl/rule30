import Rule30.CompassBellApertureSevenRippleFlight

namespace Rule30.Watched.Control.Seven.Edge.Ripple
open Twist (Command command combined Front cost remaining lower)

def due (r : Nat) (cs : List Command) := cost cs+Twist.duration r
def State (s : Row) (r : Nat) (cs : List Command) (b : Bool) (g : Command) :=
  1≤lower r cs ∧ ∃ z,Front z (remaining r cs) b ∧
    s=paste (delayRail (Twist.reader g) 0 (due r cs)) (combined r cs z)

variable {s x y : Row} {r n t : Nat} {cs : List Command} {b : Bool} {g a : Command}

theorem clocked (w : Rail) (h : Stable x) (z : Gap x n y) (u : n%7=0) (k : Nat) :
    Gap (paste (delayRail w 0 (n+k)) x) n (paste (delayRail w 0 k) y) := by
  rw [Rotor.splitRail u,←z.eq]
  exact prelude _ (d:=0) h z.silent

theorem origin (cs : List Command) (g : Command) :
    ∃ s,Gap (Twist.initial cs g) 56 s ∧ State s (Twist.rest cs.length) cs false g := by
  let m := cs.length
  let r := Twist.rest m
  let x := run (Twist.front m) 56
  let y := combined r cs x
  have v := Twist.regular (d:=56) (Twist.finite (Twist.rest cs.length) cs) (by decide)
  rw [show remaining (Twist.rest cs.length) cs=Twist.blocks m by rfl] at v
  have p : Gap (Twist.stream cs) 56 y :=
    ⟨Twist.arrival (Twist.sweep m) v (by decide),
      fun i l => (Twist.startup cs).2.2.1 i (by unfold Twist.complete;omega)⟩
  have u := clocked (Twist.reader g) (Twist.startup cs).1 p (by decide) (due r cs)
  rw [show 56+due r cs=Twist.startTime cs by unfold due r m Twist.startTime Twist.complete;omega] at u
  have w := (Twist.geometry cs).1
  exact ⟨_,u,by omega,x,Twist.loaded m,rfl⟩

theorem stable (h : Front x (remaining r cs) b) (u : 1≤lower r cs) :
    Stable (combined r cs x) := by
  intro i l
  rw [combined,Torch.base ((Twist.finite r cs).lower _ (by omega)),h.stable _ l]

theorem State.dispatch (h : State s r (a::cs) b g) :
    ∃ y,Gap s 280 y ∧ State y r cs (Twist.next a b) g := by
  obtain ⟨u,x,v,rfl⟩ := h
  have e := stable v u
  rw [Twist.space] at v
  obtain ⟨z,l,q⟩ := pass a v u
  have w := clocked (Twist.reader g) e q (by decide) (due r cs)
  rw [show 280+due r cs=due r (a::cs) by rw [due,due,Twist.span,Nat.add_assoc]] at w
  rw [Twist.less] at u
  exact ⟨_,w,by omega,z,l,rfl⟩

theorem changePlug (w : Rail) (s : Row) (r : Nat) :
    flip (paste w s) (site r)=paste w (flip s (site r)) := by
  funext i
  by_cases h : i≤0
  · simp [paste,flip,h,show i≠site r by unfold site;omega]
  simp [paste,flip,h]

theorem State.toggle (h : State s r (keep::cs) b g) :
    let i := site (remaining r cs)
    let p := run s 28
    (∀ d<28,¬alarm.fires (run s d)) ∧ p i=b ∧
    ∃ y,Gap (flip p i) 252 y ∧ State y r cs (!b) g := by
  obtain ⟨u,x,v,rfl⟩ := h
  let z := combined r (keep::cs) x
  let i := site (remaining r cs)
  have e := stable v u
  rw [Twist.space] at v
  obtain ⟨_,_,q⟩ := pass keep v u
  have p : Gap z 28 (run z 28) := ⟨rfl,fun d l => q.silent d (by omega)⟩
  have w := clocked (Twist.reader g) e p (by decide) (252+due r cs)
  rw [show 28+(252+due r cs)=due r (keep::cs) by rw [due,due,Twist.span];omega] at w
  obtain ⟨f,y,l,a⟩ := altered v u
  have k : Stable (flip (run z 28) i) := by
    intro j m
    rw [flip,if_neg (by unfold i site;omega),
      Duet.Loop.naturalLeft (d:=28) e p.silent _ m,wall,wall,show 28%7=0 by decide]
  have q' := clocked (Twist.reader g) k a (by decide) (due r cs)
  rw [Twist.less] at u
  dsimp only
  rw [w.eq,changePlug]
  refine ⟨w.silent,?_,_,q',by omega,y,l,rfl⟩
  rw [paste,if_neg (by unfold site;omega)]
  exact f

theorem State.stop (h : State s r [] b g) :
    Result s (Twist.next g b) (Twist.duration r+6) := by
  obtain ⟨u,x,v,rfl⟩ := h
  have e : combined r [] x=x := by funext i;exact Torch.base rfl
  have p : Front x r b := v
  obtain ⟨q,w⟩ := p.sampleAt
  have a := prelude (Twist.reader g) (d:=0) p.stable q
  have z := Twist.output g w
  rw [e,show due r []=Twist.duration r by simp [due,cost],Result]
  rw [Result] at z
  split
  · rename_i f;rw [if_pos f] at z;exact a.completes z
  rename_i f;rw [if_neg f] at z
  exact fun x => z (a.eventual.mp x)

end Rule30.Watched.Control.Seven.Edge.Ripple
