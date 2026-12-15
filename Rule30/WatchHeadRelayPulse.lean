import Rule30.WatchHeadRelayClock

/-!
Every instruction is written at the same gate. A distant gate
performs the same operation, leaving the arbitrary active input
encoded behind it. Both controls and both previous targets agree.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)
open HeadRom (Deck)
open Ruler (frame)

def remote (p : Target) (u : Word) (s : Nat) : Int :=
  pin (length p)-↑(HeadBeacon.gap (payload p u).length)-2*↑(cadence p u*s:Nat)

theorem trigger (p : Target) (u : Word) (d : Deck) (j s : Nat) :
    switch (length p) (view p u d j s)=bit p j := by
  have r := room (live p)
  rw [←residue p j,←programBit p d (factor p u*s) _ (Nat.mod_lt _ (live p)),switch,switch]
  apply Ruler.same (a:=-↑(depth (length p))-4) (aperture p u d j s)
  unfold gate;omega

theorem raw (p : Target) (u : Word) (d : Deck) (j s : Nat) :
    view p u d j s (pin (length p))=
      HeadBeacon.status (track p) (slot (length p) (j%length p)) (offset (length p) j) := by
  have r := room (live p)
  rw [aperture _ _ _ _ _ _ (by omega),controlAt _ _ _ _ (Nat.mod_lt _ (live p))]
  rfl

theorem localGate (p : Target) (u : Word) (d : Deck) (j s : Nat) :
    let x := view p u d j s
    let m := length p
    x (pin m-1)=false ∧ switch m x=(x (gate m) ^^ x (pin m)) := by
  have r := room (live p)
  dsimp only
  have e : view p u d j s (pin (length p)-1)=false := by
    rw [aperture _ _ _ _ _ _ (by omega),guard _ _ _ _ (Nat.mod_lt _ (live p))]
  refine ⟨e,?_⟩
  rw [switch,show 1=0+1 by decide,HeadPilot.tick,Ruler.origin,
    show gate (length p)+1=pin (length p)-1 by unfold gate;omega,
    show gate (length p)+2=pin (length p) by unfold gate;omega,e]
  simp [localRule]

theorem column (p : Target) (u : Word) (d : Deck) (j s t k : Nat)
    (a : k<(payload p u).length) :
    let T := age p u j s+t
    frame (view p u d j s) t (edge p u T+↑(Counter.tap k))=
      HeadBeacon.status (payload p u) k (offset (length p) j+t) := by
  dsimp only
  rw [view,←Ruler.add,translated,edge,show ∀ a b c : Int,a-b+c+b=a+c by intros;omega]
  have e : Fanout.observe (payload p u) (cadence p u*s+(offset (length p) j+t))=
      Fanout.observe (payload p u) (offset (length p) j+t) := by
    rw [←Fanout.compose,Fanout.return_word _ (cadence p u*s)
      (Nat.dvd_mul_right_of_dvd (modulus p u) s)]
  have h : age p u j s+t=cadence p u*s+(offset (length p) j+t)+1 := by unfold age;omega
  rw [h,←HeadBeacon.cell,←HeadBeacon.value,HeadBeacon.input _ _ _ _ a,
    HeadBeacon.statusAt _ _ _ a]
  simp only [e]

theorem position (p : Target) (u : Word) (j s t : Nat) :
    edge p u (age p u j s+t)+↑(Counter.tap (slot (length p) (j%length p)))=
      remote p u s-2*↑t := by
  rw [(mark (Nat.mod_lt j (live p))).1]
  unfold edge HeadBeacon.tip age remote pin offset
  omega

theorem mirror (p : Target) (u : Word) (d : Deck) (j s t : Nat) :
    frame (view p u d j s) t (remote p u s-2*↑t)=
      HeadBeacon.status (track p) (slot (length p) (j%length p)) (offset (length p) j+t) := by
  have h := (selected (Nat.mod_lt j (live p))).1
  rw [←position p u j s t,column _ _ _ _ _ _ _ (by rw [payloadLength];omega),
    duplicate _ _ _ _ h]

theorem farGate (p : Target) (u : Word) (d : Deck) (j s : Nat) :
    let x := view p u d j s
    let r := remote p u s
    x r=x (pin (length p)) ∧ x (r-1)=false ∧ x (r-2)=x (gate (length p)) ∧
      frame x 1 (r-2)=switch (length p) x := by
  have a := Nat.mod_lt j (live p)
  have h := (selected a).1
  have e := mirror p u d j s 0
  rw [Ruler.origin,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero,←raw p u d j s] at e
  have g := mirror p u d j s 1
  rw [Int.natCast_one,Int.mul_one,offset,instruction _ _ a,residue,←trigger p u d j s] at g
  have f : view p u d j s (remote p u s-1)=false := by
    have r := position p u j s 0
    rw [Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at r
    rw [←r,view,translated,edge,
      show ∀ a b c : Int,a-b+c-1+b=a+c-1 by intros;omega]
    exact HeadBeacon.low _ _ _ _ (by rw [payloadLength];omega)
  refine ⟨e,f,?_,g⟩
  rw [show 1=0+1 by decide,HeadPilot.tick,Ruler.origin,
    show remote p u s-2+1=remote p u s-1 by omega,
    show remote p u s-2+2=remote p u s by omega,e,f,localRule,Bool.false_or,
    (localGate p u d j s).2] at g
  exact Bool.xor_left_inj.mp g

end Rule30.HeadRelay
